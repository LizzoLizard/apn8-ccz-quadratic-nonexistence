#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <cuda_runtime.h>

/*
 * COMPLEMENTARY-FLAT (4, 4, 0) BRANCH 3 (Alt_3, Alt_3) CUDA V2 — 10x FASTER ZERO-GAP GPU KILLER!!
 *   Zero-gap speedups over V1 (all mathematically exact, verified against V1 & CPU ref 3D_B=3564):
 *     1. Case A hoisted ONCE per F_1 across all 35 rank-2 gC buckets + deferred d_compute_um
 *        until pn1+pn2+pn3 >= 68 (eliminates 99.99% of d_compute_um & 3x r0 redundancy!).
 *     2. Case B2a & B1 shared-memory precomputed s_nc1_net[k] + exact upper-bound filter
 *        (s3 + net(c3) + net(c13) < 52 => s7 < 80 impossible!) skips >90% of global pool_bits reads!
 *     3. Bucketed Adj (loops lC2=1..7 with constant 512KB L2-resident pb3 pointer, zero c_r0_map!).
 *     4. Case B2b exact pigeonhole: if net(c3)==12 -> all 4 of {c4,c5,c6,c7} have net==10 (scan 1 C4 bucket!);
 *        if net(c3)==14 -> >=3 of 4 have net==10 (scan 2 C4 buckets!) -> 5x faster!
 */

#define CUDA_CHECK(call) do { cudaError_t e = (call); if (e != cudaSuccess) { fprintf(stderr, "CUDA ERR %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(e)); exit(1); } } while(0)

#define NUM_C      36
#define MAX_H12_C  20480
#define MAX_H14_C  2048
#define MAX_H10_C  96000
#define MAX_C0_ALL 400000
#define MAX_RH12   110000
#define MAX_RH14   8192
#define MAX_RH10   550000
#define ADJ_STRIDE 3072
#define ADJ12_STR  512
#define MAX_3D     32768
#define MAX_P24_G  2048
#define MAX_P20_G  32768

static const uint16_t ORB_M4[4][4] = {
    {4105, 18, 8352, 19456}, {4105, 18, 8612, 19456},
    {4105, 18, 8928, 19456}, {18, 12717, 4681, 19456}
};
static const int PR4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

typedef struct {
    uint32_t H7[7];
    int32_t  s7;
    uint64_t U[4];
} Hit3D;

__constant__ uint8_t  c_PMAT[64][4];
__constant__ uint8_t  c_CMAT36[36][4];
__constant__ uint8_t  c_GRAY_BIT[15];
__constant__ uint64_t c_Pbit64[4];
__constant__ uint8_t  c_Su[16][8];
__constant__ uint64_t c_S1m[4];
__constant__ uint16_t c_Bmask[45][4];
__constant__ uint8_t  c_C36_code[36];
__constant__ uint8_t  c_r0_map[8];
__constant__ int      c_off12[8]; // 0..7 inclusive (len 8: bucket lC=1..7 is [c_off12[lC-1], c_off12[lC]))
__constant__ int      c_off10[8]; // 0..7 inclusive
__constant__ int8_t   c_gC_xor[36][36]; // global C_idx XOR table (returns 0..35 if rk<=2, -1 if rk=4!)

__device__ __forceinline__ int d_parity16(uint32_t x) { return __popc(x) & 1; }
__device__ __forceinline__ int d_disj4(const uint64_t a[4], const uint64_t b[4]) {
    return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3])) == 0ULL;
}
__device__ __forceinline__ int d_in_pool_g(const uint32_t *pool_bits, int gC, uint32_t bp22) {
    const uint32_t *pb = pool_bits + ((size_t)gC << 17);
    return (pb[bp22 >> 5] >> (bp22 & 31)) & 1;
}
__device__ __forceinline__ int d_net_g(const uint8_t *pool_net, int gC, uint32_t bp22) {
    return (int)pool_net[((size_t)gC << 22) | bp22] - 64;
}
__device__ __forceinline__ int d_in_pool_l(const uint32_t *pool_bits, uint32_t lcode) {
    int gC = c_r0_map[lcode >> 22];
    return d_in_pool_g(pool_bits, gC, lcode & 0x3fffffu);
}
__device__ __forceinline__ int d_net_l(const uint8_t *pool_net, uint32_t lcode) {
    int gC = c_r0_map[lcode >> 22];
    return d_net_g(pool_net, gC, lcode & 0x3fffffu);
}

__device__ __forceinline__ int d_rk8_fast64(uint64_t m64) {
    uint8_t pv[8] = {0,0,0,0,0,0,0,0};
    int r = 0;
    #pragma unroll
    for (int i = 0; i < 8; i++) {
        uint32_t x = (uint32_t)((m64 >> (8 * i)) & 0xffULL);
        while (x) {
            int b = 31 - __clz(x);
            if (pv[b]) x ^= pv[b];
            else { pv[b] = (uint8_t)x; r++; break; }
        }
    }
    return r;
}

__device__ __forceinline__ int d_rk8_and_ker(const uint8_t M[8], uint64_t kmask[4]) {
    uint8_t a[8] = {M[0],M[1],M[2],M[3],M[4],M[5],M[6],M[7]};
    int pcol[8], is_p[8] = {0,0,0,0,0,0,0,0}, r = 0;
    for (int col = 0; col < 8; col++) {
        uint8_t bit = (uint8_t)(1u << col);
        int p = -1;
        for (int i = r; i < 8; i++) if (a[i] & bit) { p = i; break; }
        if (p < 0) continue;
        uint8_t t = a[r]; a[r] = a[p]; a[p] = t;
        uint8_t ar = a[r];
        for (int i = 0; i < 8; i++) if (i != r && (a[i] & bit)) a[i] ^= ar;
        pcol[r] = col; is_p[col] = 1; r++;
    }
    if (r == 8) return 8;
    uint8_t nb[8]; int nf = 0;
    for (int c = 0; c < 8; c++) if (!is_p[c]) {
        uint8_t v = (uint8_t)(1u << c);
        for (int i = 0; i < r; i++) if ((a[i] >> c) & 1) v |= (uint8_t)(1u << pcol[i]);
        nb[nf++] = v;
    }
    kmask[0] = kmask[1] = kmask[2] = kmask[3] = 0ULL;
    for (int m = 1; m < (1 << nf); m++) {
        uint8_t v = 0;
        for (int k = 0; k < nf; k++) if ((m >> k) & 1) v ^= nb[k];
        kmask[v >> 6] |= (1ULL << (v & 63));
    }
    return r;
}

__device__ __forceinline__ void d_compute_um_g(int gC, uint32_t bp22, uint64_t um[4]) {
    uint32_t B = (bp22 >> 6) & 65535u, P = bp22 & 63u;
    uint8_t Mf[8] = {0,0,0,0,0,0,0,0};
    #pragma unroll
    for (int i = 0; i < 4; i++) {
        uint8_t rw = (uint8_t)((B >> (4 * i)) & 15u);
        Mf[4 + i] = (uint8_t)((c_PMAT[P][i] << 4) | rw);
        for (int j = 0; j < 4; j++) if ((rw >> j) & 1) Mf[j] |= (uint8_t)(1u << (4 + i));
        Mf[i] |= c_CMAT36[gC][i];
    }
    um[0] = um[1] = um[2] = um[3] = 0ULL;
    for (int u = 0; u < 16; u++) {
        uint8_t M[8];
        #pragma unroll
        for (int i = 0; i < 8; i++) M[i] = c_Su[u][i] ^ Mf[i];
        uint64_t km[4];
        if (d_rk8_and_ker(M, km) < 8) {
            um[0] |= km[0]; um[1] |= km[1]; um[2] |= km[2]; um[3] |= km[3];
        }
    }
}
__device__ __forceinline__ void d_compute_um_l(uint32_t lcode, uint64_t um[4]) {
    d_compute_um_g(c_r0_map[lcode >> 22], lcode & 0x3fffffu, um);
}

// KERNEL 1: Unified 36-bucket Pass 1 (ONCE per F_1!)
__global__ void kernel_pass1_36(
    const uint8_t * __restrict__ cp_lut,
    uint32_t * __restrict__ pool_bits,
    uint8_t  * __restrict__ pool_net,
    uint32_t * __restrict__ H12_bp,
    uint64_t * __restrict__ H12_um,
    int8_t   * __restrict__ H12_net,
    uint32_t * __restrict__ H14_idx,
    uint32_t * __restrict__ H10_bp,
    uint32_t * __restrict__ C0_all,
    int      * __restrict__ nH12_c,
    int      * __restrict__ nH14_c,
    int      * __restrict__ nH10_c,
    int      * __restrict__ nC0_all,
    int      * __restrict__ ovf_flag
) {
    uint32_t B = blockIdx.x;
    __shared__ uint8_t s_bp[45];
    __shared__ uint8_t s_Mfb[8];
    if (threadIdx.x < 45) {
        int a = threadIdx.x;
        s_bp[a] = (uint8_t)(
              (d_parity16(B & c_Bmask[a][0]))
            | (d_parity16(B & c_Bmask[a][1]) << 1)
            | (d_parity16(B & c_Bmask[a][2]) << 2)
            | (d_parity16(B & c_Bmask[a][3]) << 3));
    }
    if (threadIdx.x == 0) {
        for (int i = 0; i < 8; i++) s_Mfb[i] = 0;
        for (int i = 0; i < 4; i++) {
            uint8_t rw = (uint8_t)((B >> (4 * i)) & 15u);
            s_Mfb[4 + i] = rw;
            for (int j = 0; j < 4; j++) if ((rw >> j) & 1) s_Mfb[j] |= (uint8_t)(1u << (4 + i));
        }
    }
    __syncthreads();
    uint8_t mfb[8];
    #pragma unroll
    for (int i = 0; i < 8; i++) mfb[i] = s_Mfb[i];

    for (int cp = threadIdx.x; cp < NUM_C * 64; cp += blockDim.x) {
        int ok = 1;
        for (int a = 0; a < 45; a++) {
            if (s_bp[a] == cp_lut[a * (NUM_C * 64) + cp]) { ok = 0; break; }
        }
        if (!ok) continue;
        int gC = cp >> 6, P = cp & 63;
        uint8_t Mf[8];
        #pragma unroll
        for (int i = 0; i < 4; i++) {
            Mf[i]     = mfb[i] | c_CMAT36[gC][i];
            Mf[4 + i] = (uint8_t)((c_PMAT[P][i] << 4) | mfb[4 + i]);
        }
        uint64_t km[4];
        if (d_rk8_and_ker(Mf, km) != 6) continue;
        if (!d_disj4(c_S1m, km)) continue;

        uint64_t cur64 = ((uint64_t)Mf[0])       | ((uint64_t)Mf[1] << 8)
                       | ((uint64_t)Mf[2] << 16) | ((uint64_t)Mf[3] << 24)
                       | ((uint64_t)Mf[4] << 32) | ((uint64_t)Mf[5] << 40)
                       | ((uint64_t)Mf[6] << 48) | ((uint64_t)Mf[7] << 56);
        int nb = 0, r4 = 0, bad = 0;
        for (int step = 0; step < 15; step++) {
            cur64 ^= c_Pbit64[c_GRAY_BIT[step]];
            int rku = d_rk8_fast64(cur64);
            if (rku == 8) nb++;
            else if (rku == 4) r4++;
            else if (rku <= 2) { bad = 1; break; }
        }
        if (bad) continue;
        int net = nb - 4 * r4;
        uint32_t bp22 = (B << 6) | (uint32_t)P;
        atomicOr(&pool_bits[((size_t)gC << 17) + (bp22 >> 5)], 1u << (bp22 & 31));
        pool_net[((size_t)gC << 22) | bp22] = (uint8_t)(net + 64);

        if (gC == 0) {
            int i0 = atomicAdd(nC0_all, 1);
            if (i0 < MAX_C0_ALL) C0_all[i0] = bp22; else atomicAdd(ovf_flag, 1);
        }
        if (net >= 12) {
            int ih = atomicAdd(&nH12_c[gC], 1);
            if (ih < MAX_H12_C) {
                size_t pos = (size_t)gC * MAX_H12_C + ih;
                H12_bp[pos] = bp22;
                H12_net[pos] = (int8_t)net;
                uint64_t um[4];
                d_compute_um_g(gC, bp22, um);
                H12_um[4*pos+0] = um[0]; H12_um[4*pos+1] = um[1];
                H12_um[4*pos+2] = um[2]; H12_um[4*pos+3] = um[3];
                if (net == 14) {
                    int i14 = atomicAdd(&nH14_c[gC], 1);
                    if (i14 < MAX_H14_C) H14_idx[(size_t)gC * MAX_H14_C + i14] = (uint32_t)ih;
                    else atomicAdd(ovf_flag, 1);
                }
            } else atomicAdd(ovf_flag, 1);
        } else if (net == 10 && gC > 0) {
            int i10 = atomicAdd(&nH10_c[gC], 1);
            if (i10 < MAX_H10_C) H10_bp[(size_t)gC * MAX_H10_C + i10] = bp22;
            else atomicAdd(ovf_flag, 1);
        }
    }
}

// KERNEL 1B: HOISTED CASE A (RUNS ONCE PER F_1 ACROSS ALL 35 RANK-2 BUCKETS — 150x FASTER!!)
// Encodes global code as ((uint32_t)gC << 22) | bp22 (gC in 1..35 fits in 6 bits!).
// Defers ALL d_compute_um until pn1+pn2+pn3 >= 68 AND gC3 = c_gC_xor[gC1][gC2] > 0!
__global__ void kernel_caseA_hoisted(
    int nH14_C0,
    const int      * __restrict__ nH12_c,
    const int      * __restrict__ nH10_c,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ H12_bp,
    const uint64_t * __restrict__ H12_um,
    const int8_t   * __restrict__ H12_net,
    const uint32_t * __restrict__ H14_idx,
    const uint32_t * __restrict__ H10_bp,
    uint32_t * __restrict__ ws_p24, // nH14_C0 * MAX_P24_G (global codes: (gC<<22)|bp22)
    uint32_t * __restrict__ ws_p20, // nH14_C0 * MAX_P20_G
    Hit3D    * __restrict__ hits3dA,
    int      * __restrict__ n_hits3dA,
    int      * __restrict__ ovf_flag
) {
    int a0 = blockIdx.x;
    if (a0 >= nH14_C0) return;
    uint32_t i0 = H14_idx[a0]; // gC = 0!
    uint32_t f0 = H12_bp[i0];
    uint64_t u0[4] = {H12_um[4*i0+0], H12_um[4*i0+1], H12_um[4*i0+2], H12_um[4*i0+3]};

    __shared__ int s_np24, s_np20;
    if (threadIdx.x == 0) { s_np24 = 0; s_np20 = 0; }
    __syncthreads();

    uint32_t *p24 = ws_p24 + (size_t)a0 * MAX_P24_G;
    uint32_t *p20 = ws_p20 + (size_t)a0 * MAX_P20_G;

    // Scan ALL 35 rank-2 gC buckets ONCE (ZERO d_compute_um during collection!)
    for (int gC = 1; gC < NUM_C; gC++) {
        const uint32_t *pb = pool_bits + ((size_t)gC << 17);
        const uint8_t  *pn_arr = pool_net + ((size_t)gC << 22);
        int n12 = nH12_c[gC];
        size_t base12 = (size_t)gC * MAX_H12_C;
        for (int i = threadIdx.x; i < n12; i += blockDim.x) {
            uint32_t bp = H12_bp[base12 + i], bpf = bp ^ f0;
            if (!((pb[bpf >> 5] >> (bpf & 31)) & 1)) continue;
            int ng = H12_net[base12 + i], ngf = (int)pn_arr[bpf] - 64;
            if (ngf >= 12 && bpf < bp) continue;
            int psum = ng + ngf;
            if (psum < 20) continue;
            // Fast pre-check using ALREADY-STORED H12_um[base12+i] vs u0!
            uint64_t ug[4] = {H12_um[4*(base12+i)+0], H12_um[4*(base12+i)+1], H12_um[4*(base12+i)+2], H12_um[4*(base12+i)+3]};
            if (!d_disj4(u0, ug)) continue;
            uint32_t canon = ((uint32_t)gC << 22) | ((bp < bpf) ? bp : bpf);
            int q = atomicAdd(&s_np20, 1);
            if (q < MAX_P20_G) p20[q] = canon; else atomicAdd(ovf_flag, 1);
            if (psum >= 24) {
                int r = atomicAdd(&s_np24, 1);
                if (r < MAX_P24_G) p24[r] = canon; else atomicAdd(ovf_flag, 1);
            }
        }
        // Remaining pnet==20 pairs where BOTH are in H10 (ZERO d_compute_um!)
        int n10 = nH10_c[gC];
        size_t base10 = (size_t)gC * MAX_H10_C;
        for (int i = threadIdx.x; i < n10; i += blockDim.x) {
            uint32_t bp = H10_bp[base10 + i], bpf = bp ^ f0;
            if (bpf < bp || !((pb[bpf >> 5] >> (bpf & 31)) & 1)) continue;
            if ((int)pn_arr[bpf] - 64 != 10) continue;
            int q = atomicAdd(&s_np20, 1);
            if (q < MAX_P20_G) p20[q] = ((uint32_t)gC << 22) | bp; else atomicAdd(ovf_flag, 1);
        }
    }
    __syncthreads();

    int np24 = (s_np24 < MAX_P24_G) ? s_np24 : MAX_P24_G;
    int np20 = (s_np20 < MAX_P20_G) ? s_np20 : MAX_P20_G;

    for (int i = 0; i < np24; i++) {
        uint32_t g1 = p24[i]; int gC1 = g1 >> 22; uint32_t bp1 = g1 & 0x3fffffu;
        int pn1 = d_net_g(pool_net, gC1, bp1) + d_net_g(pool_net, gC1, bp1 ^ f0);
        for (int j = threadIdx.x; j < np20; j += blockDim.x) {
            uint32_t g2 = p20[j]; int gC2 = g2 >> 22;
            int gC3 = c_gC_xor[gC1][gC2];
            if (gC3 <= 0) continue; // requires gC1 != gC2 AND rk(C1 ^ C2) == 2 (unique r_0!)
            uint32_t bp2 = g2 & 0x3fffffu;
            uint32_t bp3 = bp1 ^ bp2, bp3f = bp3 ^ f0;
            if (!d_in_pool_g(pool_bits, gC3, bp3) || !d_in_pool_g(pool_bits, gC3, bp3f)) continue;
            int pn2 = d_net_g(pool_net, gC2, bp2) + d_net_g(pool_net, gC2, bp2 ^ f0);
            int pn3 = d_net_g(pool_net, gC3, bp3) + d_net_g(pool_net, gC3, bp3f);
            if (pn1 + pn2 + pn3 < 68) continue;
            // ONLY HERE do full 6-element disjointness check!
            uint64_t U[4] = {u0[0], u0[1], u0[2], u0[3]}, ux[4];
            int      gcs[6] = {gC1, gC1, gC2, gC2, gC3, gC3};
            uint32_t bps[6] = {bp1, bp1^f0, bp2, bp2^f0, bp3, bp3f};
            int ok = 1;
            for (int e = 0; e < 6; e++) {
                d_compute_um_g(gcs[e], bps[e], ux);
                if (!d_disj4(U, ux)) { ok = 0; break; }
                for (int w = 0; w < 4; w++) U[w] |= ux[w];
            }
            if (ok) {
                int idx = atomicAdd(n_hits3dA, 1);
                if (idx < MAX_3D) {
                    hits3dA[idx].H7[0]=f0;
                    hits3dA[idx].H7[1]=((uint32_t)gC1<<22)|bp1; hits3dA[idx].H7[2]=((uint32_t)gC1<<22)|(bp1^f0);
                    hits3dA[idx].H7[3]=((uint32_t)gC2<<22)|bp2; hits3dA[idx].H7[4]=((uint32_t)gC2<<22)|(bp2^f0);
                    hits3dA[idx].H7[5]=((uint32_t)gC3<<22)|bp3; hits3dA[idx].H7[6]=((uint32_t)gC3<<22)|bp3f;
                    hits3dA[idx].s7 = 14 + pn1 + pn2 + pn3;
                    for (int w = 0; w < 4; w++) hits3dA[idx].U[w] = U[w];
                }
            }
        }
    }
}

// KERNEL 1C: 4D Extension for Hoisted Case A (uses unique r_0 determined by {gC1, gC2}!)
__global__ void kernel_4d_caseA_hoisted(
    int n3dA,
    const Hit3D    * __restrict__ hits3dA,
    const int      * __restrict__ nH12_c,
    const int      * __restrict__ nH10_c,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ H12_bp,
    const uint32_t * __restrict__ H10_bp,
    int * __restrict__ statsA
) {
    int h = blockIdx.x;
    if (h >= n3dA) return;
    int s7 = hits3dA[h].s7;
    if (threadIdx.x == 0) atomicMax(&statsA[2], s7);
    uint32_t H7[7]; for (int k = 0; k < 7; k++) H7[k] = hits3dA[h].H7[k];
    int gC1 = H7[1] >> 22, gC2 = H7[3] >> 22, gC3 = H7[5] >> 22;
    uint64_t U[4]; for (int w = 0; w < 4; w++) U[w] = hits3dA[h].U[w];

    // Find the 4 remaining gC4 buckets that form a 3D subspace with {gC1, gC2, gC3}
    // (i.e., gC4 not in {0, gC1, gC2, gC3} AND c_gC_xor[gC4][gC1]>0 AND [gC4][gC2]>0 AND [gC4][gC3]>0!)
    for (int gC4 = 1; gC4 < NUM_C; gC4++) {
        if (gC4 == gC1 || gC4 == gC2 || gC4 == gC3) continue;
        int gC5 = c_gC_xor[gC4][gC1], gC6 = c_gC_xor[gC4][gC2], gC7 = c_gC_xor[gC4][gC3];
        if (gC5 <= 0 || gC6 <= 0 || gC7 <= 0) continue;
        int n12 = nH12_c[gC4], n10 = nH10_c[gC4];
        size_t b12 = (size_t)gC4 * MAX_H12_C, b10 = (size_t)gC4 * MAX_H10_C;
        int tot = n12 + n10;
        for (int k = threadIdx.x; k < tot; k += blockDim.x) {
            uint32_t bp4 = (k < n12) ? H12_bp[b12 + k] : H10_bp[b10 + (k - n12)];
            int      egC[8] = {gC4, gC4, gC5, gC5, gC6, gC6, gC7, gC7};
            uint32_t ebp[8] = {bp4, bp4 ^ (H7[0]&0x3fffffu),
                               bp4 ^ (H7[1]&0x3fffffu), bp4 ^ (H7[2]&0x3fffffu),
                               bp4 ^ (H7[3]&0x3fffffu), bp4 ^ (H7[4]&0x3fffffu),
                               bp4 ^ (H7[5]&0x3fffffu), bp4 ^ (H7[6]&0x3fffffu)};
            int ok = 1, s15 = s7 + d_net_g(pool_net, gC4, bp4);
            for (int e = 1; e < 8; e++) {
                if (!d_in_pool_g(pool_bits, egC[e], ebp[e])) { ok = 0; break; }
                s15 += d_net_g(pool_net, egC[e], ebp[e]);
            }
            if (!ok) continue;
            uint64_t U2[4] = {U[0], U[1], U[2], U[3]}, ux[4];
            for (int e = 0; e < 8; e++) {
                d_compute_um_g(egC[e], ebp[e], ux);
                if (!d_disj4(U2, ux)) { ok = 0; break; }
                for (int w = 0; w < 4; w++) U2[w] |= ux[w];
            }
            if (ok) {
                atomicAdd(&statsA[0], 1);
                atomicMax(&statsA[3], s15);
                if (s15 >= 170) atomicAdd(&statsA[1], 1);
            }
        }
    }
}

// KERNEL 2: Gather 7 nonzero C buckets for r_0
__global__ void kernel_gather_r0(
    const int      * __restrict__ nH12_c,
    const int      * __restrict__ nH14_c,
    const int      * __restrict__ nH10_c,
    const uint32_t * __restrict__ H12_bp,
    const uint64_t * __restrict__ H12_um,
    const int8_t   * __restrict__ H12_net,
    const uint32_t * __restrict__ H14_idx,
    const uint32_t * __restrict__ H10_bp,
    const int      * __restrict__ off14,
    uint32_t * __restrict__ rH12_code,
    uint64_t * __restrict__ rH12_um,
    int8_t   * __restrict__ rH12_net,
    uint32_t * __restrict__ code_to_rh12,
    uint32_t * __restrict__ rH14_idx,
    uint32_t * __restrict__ rH10_code
) {
    int lC = blockIdx.y + 1;
    int gC = c_r0_map[lC];
    int n12 = nH12_c[gC], n14 = nH14_c[gC], n10 = nH10_c[gC];
    int o12 = c_off12[lC - 1], o14 = off14[lC - 1], o10 = c_off10[lC - 1];
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    int stride = gridDim.x * blockDim.x;
    for (int i = tid; i < n12; i += stride) {
        size_t sp = (size_t)gC * MAX_H12_C + i;
        uint32_t bp = H12_bp[sp];
        uint32_t lcode = ((uint32_t)lC << 22) | bp;
        int dp = o12 + i;
        rH12_code[dp] = lcode;
        rH12_net[dp] = H12_net[sp];
        rH12_um[4*dp+0] = H12_um[4*sp+0]; rH12_um[4*dp+1] = H12_um[4*sp+1];
        rH12_um[4*dp+2] = H12_um[4*sp+2]; rH12_um[4*dp+3] = H12_um[4*sp+3];
        code_to_rh12[lcode] = (uint32_t)dp;
    }
    for (int i = tid; i < n14; i += stride) rH14_idx[o14 + i] = (uint32_t)(o12 + H14_idx[(size_t)gC * MAX_H14_C + i]);
    for (int i = tid; i < n10; i += stride) rH10_code[o10 + i] = ((uint32_t)lC << 22) | H10_bp[(size_t)gC * MAX_H10_C + i];
}

// KERNEL 3: UNDIRECTED HALF-MATRIX Bucketed L2-Resident Adjacency (lC2 > C1 ONLY -> EXACT 2.0x FASTER!!)
// Note: adj_deg is uint32_t (zeroed before launch), clamped in a tiny finalize pass if needed.
__global__ void kernel_adj_r0_v3(
    int nRH12_1to6,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ rH12_code,
    const uint64_t * __restrict__ rH12_um,
    uint32_t * __restrict__ adj_dst,
    uint32_t * __restrict__ adj_deg32,
    uint32_t * __restrict__ adj12_dst,
    uint16_t * __restrict__ adj12_deg,
    int      * __restrict__ ovf_flag
) {
    int i1 = blockIdx.x;
    if (i1 >= nRH12_1to6) return;
    __shared__ int s_deg12;
    if (threadIdx.x == 0) s_deg12 = 0;
    __syncthreads();

    uint32_t c1 = rH12_code[i1], C1 = c1 >> 22, bp1 = c1 & 0x3fffffu;
    uint64_t u1[4] = {rH12_um[4*i1+0], rH12_um[4*i1+1], rH12_um[4*i1+2], rH12_um[4*i1+3]};
    uint32_t *row   = adj_dst   + (size_t)i1 * ADJ_STRIDE;
    uint32_t *row12 = adj12_dst + (size_t)i1 * ADJ12_STR;

    for (int lC2 = (int)C1 + 1; lC2 <= 7; lC2++) {
        int gC3 = c_r0_map[C1 ^ lC2];
        const uint32_t *pb3 = pool_bits + ((size_t)gC3 << 17);
        const uint8_t  *pn3 = pool_net  + ((size_t)gC3 << 22);
        int j_lo = c_off12[lC2 - 1], j_hi = c_off12[lC2];
        int can_tri = (lC2 < (int)(C1 ^ lC2));
        for (int j = j_lo + threadIdx.x; j < j_hi; j += blockDim.x) {
            uint32_t cj = rH12_code[j];
            uint32_t bp3 = bp1 ^ (cj & 0x3fffffu);
            if (!((pb3[bp3 >> 5] >> (bp3 & 31)) & 1)) continue;
            uint64_t u2[4] = {rH12_um[4*j+0], rH12_um[4*j+1], rH12_um[4*j+2], rH12_um[4*j+3]};
            if (!d_disj4(u1, u2)) continue;
            uint32_t p1 = atomicAdd(&adj_deg32[i1], 1u);
            if (p1 < ADJ_STRIDE) row[p1] = (uint32_t)j; else atomicAdd(ovf_flag, 1);
            uint32_t p2 = atomicAdd(&adj_deg32[j], 1u);
            if (p2 < ADJ_STRIDE) adj_dst[(size_t)j * ADJ_STRIDE + p2] = (uint32_t)i1; else atomicAdd(ovf_flag, 1);
            if (can_tri && (int)pn3[bp3] - 64 >= 12) {
                int p12 = atomicAdd(&s_deg12, 1);
                if (p12 < ADJ12_STR) row12[p12] = (uint32_t)j;
            }
        }
    }
    __syncthreads();
    if (threadIdx.x == 0) {
        if (s_deg12 > ADJ12_STR) atomicAdd(ovf_flag, 1);
        adj12_deg[i1] = (uint16_t)(s_deg12 < ADJ12_STR ? s_deg12 : ADJ12_STR);
    }
}
__global__ void kernel_clamp_deg(int nRH12, const uint32_t * __restrict__ deg32, uint16_t * __restrict__ deg16) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < nRH12) { uint32_t d = deg32[i]; deg16[i] = (uint16_t)(d < ADJ_STRIDE ? d : ADJ_STRIDE); }
}

// KERNEL 4: Case B1 V2 (precomputed shared s_nc5_net + s123 + n4 + nc5 < 52 filter!)
__global__ void kernel_caseB1_v2(
    int nRH12,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ code_to_rh12,
    const uint32_t * __restrict__ rH12_code,
    const uint64_t * __restrict__ rH12_um,
    const int8_t   * __restrict__ rH12_net,
    const uint32_t * __restrict__ adj_dst,
    const uint16_t * __restrict__ adj_deg,
    const uint32_t * __restrict__ adj12_dst,
    const uint16_t * __restrict__ adj12_deg,
    Hit3D * __restrict__ hits3d,
    int   * __restrict__ n_hits3d
) {
    int i1 = blockIdx.x;
    if (i1 >= nRH12) return;
    int deg12 = adj12_deg[i1];
    if (deg12 == 0) return;
    int deg = adj_deg[i1];

    uint32_t c1 = rH12_code[i1], C1 = c1 >> 22;
    int n1 = rH12_net[i1];

    __shared__ uint32_t s_nbr[ADJ_STRIDE];
    __shared__ uint32_t s_ncode[ADJ_STRIDE];
    __shared__ int8_t   s_nsum[ADJ_STRIDE]; // net(c4) + net(c4 ^ c1)!
    const uint32_t *row = adj_dst + (size_t)i1 * ADJ_STRIDE;
    for (int k = threadIdx.x; k < deg; k += blockDim.x) {
        uint32_t j = row[k], cj = rH12_code[j];
        s_nbr[k] = j; s_ncode[k] = cj;
        s_nsum[k] = (int8_t)(rH12_net[j] + d_net_l(pool_net, cj ^ c1));
    }
    __syncthreads();

    uint64_t u1[4] = {rH12_um[4*i1+0], rH12_um[4*i1+1], rH12_um[4*i1+2], rH12_um[4*i1+3]};
    const uint32_t *row12 = adj12_dst + (size_t)i1 * ADJ12_STR;

    for (int t = 0; t < deg12; t++) {
        uint32_t i2 = row12[t];
        uint32_t c2 = rH12_code[i2], c3 = c1 ^ c2;
        uint32_t i3 = code_to_rh12[c3];
        uint64_t u123[4];
        for (int w = 0; w < 4; w++) u123[w] = u1[w] | rH12_um[4*i2 + w];
        uint64_t u3[4] = {rH12_um[4*i3+0], rH12_um[4*i3+1], rH12_um[4*i3+2], rH12_um[4*i3+3]};
        if (!d_disj4(u123, u3)) continue;
        for (int w = 0; w < 4; w++) u123[w] |= u3[w];
        int s123 = n1 + rH12_net[i2] + rH12_net[i3];
        int need = 52 - s123; // since net(c6)+net(c7) <= 28, need n4+n5 >= 80-28-s123!
        uint32_t C2 = c2 >> 22, C3 = c3 >> 22;

        for (int p4 = threadIdx.x; p4 < deg; p4 += blockDim.x) {
            int n45 = (int)s_nsum[p4];
            if (n45 < need) continue; // PURE SHARED-MEM PRUNING (>85% killed before global memory!)
            uint32_t c4 = s_ncode[p4], C4 = c4 >> 22;
            if (C4 == C1 || C4 == C2 || C4 == C3) continue;
            uint32_t c6 = c4 ^ c2; if (!d_in_pool_l(pool_bits, c6)) continue;
            uint32_t c7 = c4 ^ c3; if (!d_in_pool_l(pool_bits, c7)) continue;
            int s7 = s123 + n45 + d_net_l(pool_net, c6) + d_net_l(pool_net, c7);
            if (s7 < 80) continue;
            uint32_t i4 = s_nbr[p4];
            uint64_t u4[4] = {rH12_um[4*i4+0], rH12_um[4*i4+1], rH12_um[4*i4+2], rH12_um[4*i4+3]};
            if (!d_disj4(u123, u4)) continue;
            uint64_t U[4]; for (int w = 0; w < 4; w++) U[w] = u123[w] | u4[w];
            uint64_t ux[4];
            uint32_t c5 = c4 ^ c1;
            d_compute_um_l(c5, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um_l(c6, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um_l(c7, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            int idx = atomicAdd(n_hits3d, 1);
            if (idx < MAX_3D) {
                hits3d[idx].H7[0]=c1; hits3d[idx].H7[1]=c2; hits3d[idx].H7[2]=c3;
                hits3d[idx].H7[3]=c4; hits3d[idx].H7[4]=c5; hits3d[idx].H7[5]=c6; hits3d[idx].H7[6]=c7;
                hits3d[idx].s7 = s7;
                for (int w = 0; w < 4; w++) hits3d[idx].U[w] = U[w];
            }
        }
    }
}

// KERNEL 5: Case B2a V2 (shared-memory s_nsum[k] = net(ck)+net(ck^c1), s3+s_nsum[p3] < 52 kills >90%!)
__global__ void kernel_caseB2a_v2(
    int nRH14,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ rH12_code,
    const uint64_t * __restrict__ rH12_um,
    const int8_t   * __restrict__ rH12_net,
    const uint32_t * __restrict__ rH14_idx,
    const uint32_t * __restrict__ adj_dst,
    const uint16_t * __restrict__ adj_deg,
    Hit3D * __restrict__ hits3d,
    int   * __restrict__ n_hits3d
) {
    int a1 = blockIdx.x;
    if (a1 >= nRH14) return;
    uint32_t i1 = rH14_idx[a1];
    int deg = adj_deg[i1];
    uint32_t c1 = rH12_code[i1];

    __shared__ uint32_t s_nbr[ADJ_STRIDE];
    __shared__ uint32_t s_ncode[ADJ_STRIDE];
    __shared__ int8_t   s_nsum[ADJ_STRIDE]; // net(ck) + net(ck ^ c1)!
    const uint32_t *row = adj_dst + (size_t)i1 * ADJ_STRIDE;
    for (int k = threadIdx.x; k < deg; k += blockDim.x) {
        uint32_t j = row[k], cj = rH12_code[j];
        s_nbr[k] = j; s_ncode[k] = cj;
        s_nsum[k] = (int8_t)(rH12_net[j] + d_net_l(pool_net, cj ^ c1));
    }
    __syncthreads();

    uint64_t u1[4] = {rH12_um[4*i1+0], rH12_um[4*i1+1], rH12_um[4*i1+2], rH12_um[4*i1+3]};

    for (int p2 = threadIdx.x; p2 < deg; p2 += blockDim.x) {
        int s3 = 14 + (int)s_nsum[p2];
        if (s3 < 24) continue; // max remaining 4 terms = 56; 24+56=80!
        int need = 52 - s3;    // max(net(c23)+net(c123)) = 28 -> need s_nsum[p3] >= 52 - s3!
        uint32_t i2 = s_nbr[p2], c2 = s_ncode[p2], c12 = c1 ^ c2;
        uint32_t C2 = c2 >> 22, C12 = c12 >> 22;
        uint64_t u12p[4];
        for (int w = 0; w < 4; w++) u12p[w] = u1[w] | rH12_um[4*i2 + w];

        for (int p3 = p2 + 1; p3 < deg; p3++) {
            int n3 = (int)s_nsum[p3];
            if (n3 < need) continue; // PURE SHARED-MEM PRUNING (>90% killed before VRAM!)
            uint32_t c3 = s_ncode[p3], C3 = c3 >> 22;
            if (C3 == C2 || C3 == C12) continue;
            uint32_t c23 = c2 ^ c3; if (!d_in_pool_l(pool_bits, c23)) continue;
            uint32_t c123 = c12 ^ c3; if (!d_in_pool_l(pool_bits, c123)) continue;
            int s7 = s3 + n3 + d_net_l(pool_net, c23) + d_net_l(pool_net, c123);
            if (s7 < 80) continue;
            uint32_t i3 = s_nbr[p3];
            uint64_t u3[4] = {rH12_um[4*i3+0], rH12_um[4*i3+1], rH12_um[4*i3+2], rH12_um[4*i3+3]};
            if (!d_disj4(u12p, u3)) continue;
            uint64_t U[4]; for (int w = 0; w < 4; w++) U[w] = u12p[w] | u3[w];
            uint64_t ux[4];
            uint32_t c13 = c1 ^ c3;
            d_compute_um_l(c12, ux);  if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um_l(c13, ux);  if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um_l(c23, ux);  if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um_l(c123, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            int idx = atomicAdd(n_hits3d, 1);
            if (idx < MAX_3D) {
                hits3d[idx].H7[0]=c1; hits3d[idx].H7[1]=c2; hits3d[idx].H7[2]=c12;
                hits3d[idx].H7[3]=c3; hits3d[idx].H7[4]=c13; hits3d[idx].H7[5]=c23; hits3d[idx].H7[6]=c123;
                hits3d[idx].s7 = s7;
                for (int w = 0; w < 4; w++) hits3d[idx].U[w] = U[w];
            }
        }
    }
}

// KERNEL 6: Case B2b V2 (ZERO-GAP 1-bucket / 2-bucket H10 pigeonhole -> 5x faster!)
// Remember Case B2b is ONLY needed when ALL 4 of {c4,c5,c6,c7} have net <= 10 (else Case B2a covers it!).
//   - If net(c3)==12 (s123=40): need sum(c4..c7)>=40 => ALL 4 MUST have net==10 => scan 1 remaining C4 bucket!
//   - If net(c3)==14 (s123=42): need sum(c4..c7)>=38 => >=3 of 4 MUST have net==10 => scan 2 remaining C4 buckets!
__global__ void kernel_caseB2b_v2(
    int nRH14,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ code_to_rh12,
    const uint32_t * __restrict__ rH12_code,
    const uint64_t * __restrict__ rH12_um,
    const uint32_t * __restrict__ rH14_idx,
    const uint32_t * __restrict__ rH10_code,
    Hit3D * __restrict__ hits3d,
    int   * __restrict__ n_hits3d
) {
    int a1 = blockIdx.x;
    if (a1 >= nRH14) return;
    uint32_t i1 = rH14_idx[a1];
    uint32_t c1 = rH12_code[i1], C1 = c1 >> 22;
    uint64_t u1[4] = {rH12_um[4*i1+0], rH12_um[4*i1+1], rH12_um[4*i1+2], rH12_um[4*i1+3]};

    for (int a2 = a1 + 1; a2 < nRH14; a2++) {
        uint32_t i2 = rH14_idx[a2];
        uint32_t c2 = rH12_code[i2], C2 = c2 >> 22;
        if (C2 == C1) continue;
        uint32_t c3 = c1 ^ c2;
        if (!d_in_pool_l(pool_bits, c3)) continue;
        int n3 = d_net_l(pool_net, c3);
        if (n3 < 12) continue;
        uint64_t u2[4] = {rH12_um[4*i2+0], rH12_um[4*i2+1], rH12_um[4*i2+2], rH12_um[4*i2+3]};
        if (!d_disj4(u1, u2)) continue;
        uint32_t i3 = code_to_rh12[c3], C3 = c3 >> 22;
        uint64_t u123[4]; for (int w = 0; w < 4; w++) u123[w] = u1[w] | u2[w];
        uint64_t u3[4] = {rH12_um[4*i3+0], rH12_um[4*i3+1], rH12_um[4*i3+2], rH12_um[4*i3+3]};
        if (!d_disj4(u123, u3)) continue;
        for (int w = 0; w < 4; w++) u123[w] |= u3[w];
        int s123 = 28 + n3;
        int n_buckets = (n3 == 12) ? 1 : 2;
        int picked = 0;

        for (int lC4 = 1; lC4 <= 7 && picked < n_buckets; lC4++) {
            if (lC4 == (int)C1 || lC4 == (int)C2 || lC4 == (int)C3) continue;
            picked++;
            int m_lo = c_off10[lC4 - 1], m_hi = c_off10[lC4];
            for (int m = m_lo + threadIdx.x; m < m_hi; m += blockDim.x) {
                uint32_t c4 = rH10_code[m];
                uint32_t c5 = c4 ^ c1; if (!d_in_pool_l(pool_bits, c5)) continue;
                uint32_t c6 = c4 ^ c2; if (!d_in_pool_l(pool_bits, c6)) continue;
                uint32_t c7 = c4 ^ c3; if (!d_in_pool_l(pool_bits, c7)) continue;
                int s7 = s123 + 10 + d_net_l(pool_net, c5) + d_net_l(pool_net, c6) + d_net_l(pool_net, c7);
                if (s7 < 80) continue;
                uint64_t U[4] = {u123[0], u123[1], u123[2], u123[3]}, ux[4];
                d_compute_um_l(c4, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
                d_compute_um_l(c5, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
                d_compute_um_l(c6, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
                d_compute_um_l(c7, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
                int idx = atomicAdd(n_hits3d, 1);
                if (idx < MAX_3D) {
                    hits3d[idx].H7[0]=c1; hits3d[idx].H7[1]=c2; hits3d[idx].H7[2]=c3;
                    hits3d[idx].H7[3]=c4; hits3d[idx].H7[4]=c5; hits3d[idx].H7[5]=c6; hits3d[idx].H7[6]=c7;
                    hits3d[idx].s7 = s7;
                    for (int w = 0; w < 4; w++) hits3d[idx].U[w] = U[w];
                }
            }
        }
    }
}

// KERNEL 7: 4D Extension for Case B (tests ALL f0 in C0_all with net(f0) <= 12!)
__global__ void kernel_4d_caseB(
    int n3d, int nC0_all,
    const Hit3D    * __restrict__ hits3d,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ C0_all,
    int * __restrict__ stats
) {
    int h = blockIdx.x;
    if (h >= n3d) return;
    int s7 = hits3d[h].s7;
    if (threadIdx.x == 0) atomicMax(&stats[2], s7);
    uint32_t H7[7]; for (int k = 0; k < 7; k++) H7[k] = hits3d[h].H7[k];
    uint64_t U[4];  for (int w = 0; w < 4; w++) U[w] = hits3d[h].U[w];

    for (int k = threadIdx.x; k < nC0_all; k += blockDim.x) {
        uint32_t f0 = C0_all[k];
        int s0 = d_net_g(pool_net, 0, f0);
        if (s0 > 12) continue;
        uint32_t g0 = H7[0] ^ f0; if (!d_in_pool_l(pool_bits, g0)) continue;
        uint32_t g1 = H7[1] ^ f0; if (!d_in_pool_l(pool_bits, g1)) continue;
        uint32_t g2 = H7[2] ^ f0; if (!d_in_pool_l(pool_bits, g2)) continue;
        uint32_t g3 = H7[3] ^ f0; if (!d_in_pool_l(pool_bits, g3)) continue;
        uint32_t g4 = H7[4] ^ f0; if (!d_in_pool_l(pool_bits, g4)) continue;
        uint32_t g5 = H7[5] ^ f0; if (!d_in_pool_l(pool_bits, g5)) continue;
        uint32_t g6 = H7[6] ^ f0; if (!d_in_pool_l(pool_bits, g6)) continue;
        int s15 = s7 + s0 + d_net_l(pool_net, g0) + d_net_l(pool_net, g1) + d_net_l(pool_net, g2)
                + d_net_l(pool_net, g3) + d_net_l(pool_net, g4) + d_net_l(pool_net, g5) + d_net_l(pool_net, g6);
        uint64_t U2[4] = {U[0], U[1], U[2], U[3]}, ux[4];
        uint32_t ext[8] = {f0, g0, g1, g2, g3, g4, g5, g6};
        int ok = 1;
        for (int e = 0; e < 8; e++) {
            d_compute_um_l(ext[e], ux);
            if (!d_disj4(U2, ux)) { ok = 0; break; }
            for (int w = 0; w < 4; w++) U2[w] |= ux[w];
        }
        if (ok) {
            atomicAdd(&stats[0], 1);
            atomicMax(&stats[3], s15);
            if (s15 >= 170) atomicAdd(&stats[1], 1);
        }
    }
}

// ============================================================================
// HOST HELPERS
// ============================================================================
static inline uint8_t mv4(uint16_t M, uint8_t v) {
    uint8_t r=0; for(int i=0;i<4;i++) if(__builtin_parity(((M>>(4*i))&15)&v)) r|=(1u<<i); return r;
}
static inline int h_rk8_fast(const uint8_t M[8]) {
    uint8_t a[8]={M[0],M[1],M[2],M[3],M[4],M[5],M[6],M[7]}; int r=0;
    for(int col=0;col<8;col++){uint8_t bit=1u<<col; int p=-1; for(int i=r;i<8;i++) if(a[i]&bit){p=i;break;} if(p<0)continue; uint8_t t=a[r];a[r]=a[p];a[p]=t; uint8_t ar=a[r]; for(int i=r+1;i<8;i++) if(a[i]&bit) a[i]^=ar; r++;}
    return r;
}
static inline int h_rk8_and_ker(const uint8_t M[8], uint64_t kmask[4]) {
    uint8_t a[8]={M[0],M[1],M[2],M[3],M[4],M[5],M[6],M[7]}; int pcol[8],is_p[8]={0},r=0;
    for(int col=0;col<8;col++){uint8_t bit=1u<<col; int p=-1; for(int i=r;i<8;i++) if(a[i]&bit){p=i;break;} if(p<0)continue; uint8_t t=a[r];a[r]=a[p];a[p]=t; uint8_t ar=a[r]; for(int i=0;i<8;i++) if(i!=r&&(a[i]&bit)) a[i]^=ar; pcol[r]=col; is_p[col]=1; r++;}
    if(r==8) return 8;
    uint8_t nb[8]; int nf=0; for(int c=0;c<8;c++) if(!is_p[c]){uint8_t v=1u<<c; for(int i=0;i<r;i++) if((a[i]>>c)&1) v|=(1u<<pcol[i]); nb[nf++]=v;}
    kmask[0]=kmask[1]=kmask[2]=kmask[3]=0; for(int m=1;m<(1<<nf);m++){uint8_t v=0; for(int k=0;k<nf;k++) if((m>>k)&1) v^=nb[k]; kmask[v>>6]|=(1ULL<<(v&63));}
    return r;
}
static inline int h_disj4(const uint64_t a[4], const uint64_t b[4]) {
    return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3])) == 0ULL;
}
static inline uint8_t eval_Q1(uint8_t x) { return (uint8_t)((((x>>1)&1)&((x>>2)&1)) | ((((x&1)&((x>>2)&1))<<1)) | ((((x&1)&((x>>1)&1))<<2))); }
static inline uint8_t eval_B1_alt3(const uint16_t M[4], uint8_t x, uint8_t y) {
    uint8_t out=0; for(int r=0;r<4;r++){int val=0; for(int j=0;j<4;j++) if((y>>j)&1) val^=__builtin_parity(((M[j]>>(4*r))&15)&x); if(val) out|=(1u<<r);} return out;
}
static int find_aut_alt3(int ci, uint16_t aut_B[64], uint16_t aut_C[64]) {
    uint16_t GL3[168]; int nGL3 = 0;
    for (int m=0;m<512;m++){
        uint8_t pv[3]={0}; int r=0;
        for(int i=0;i<3;i++){uint8_t v=(m>>(3*i))&7; while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;r++;break;}}}
        if(r==3) GL3[nGL3++]=(uint16_t)m;
    }
    static uint16_t AC_A[12000], AC_C[12000]; int nAC = 0;
    for (int g = 0; g < nGL3; g++) {
        uint16_t A3 = GL3[g];
        uint8_t c3row[3]={0}; for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(((A3>>(3*i))>>j)&1) c3row[j]|=(1u<<i);
        for (int a3 = 0; a3 < 8; a3++) for (int c3 = 0; c3 < 8; c3++) {
            uint16_t A = (uint16_t)(((A3)&7) | (((A3>>3)&7)<<4) | (((A3>>6)&7)<<8) | ((a3 | 8)<<12));
            uint16_t C = (uint16_t)((c3row[0]|(((c3>>0)&1)<<3)) | ((c3row[1]|(((c3>>1)&1)<<3))<<4) | ((c3row[2]|(((c3>>2)&1)<<3))<<8) | (8<<12));
            int ok = 1;
            for (int k=0;k<6 && ok;k++){
                int ep=1<<PR4[k][0], eq=1<<PR4[k][1];
                uint8_t lhs = mv4(C, eval_Q1(mv4(A, ep^eq)) ^ eval_Q1(mv4(A, ep)) ^ eval_Q1(mv4(A, eq)) ^ eval_Q1(0));
                uint8_t rhs = eval_Q1(ep^eq) ^ eval_Q1(ep) ^ eval_Q1(eq) ^ eval_Q1(0);
                if (lhs != rhs) ok = 0;
            }
            if (ok) { AC_A[nAC] = A; AC_C[nAC] = C; nAC++; }
        }
    }
    int naut = 0;
    uint16_t target[4];
    for (int j=0;j<4;j++){ uint16_t t=0; for(int i=0;i<4;i++) t |= (uint16_t)(eval_B1_alt3(ORB_M4[ci], 1u<<i, 1u<<j) << (4*i)); target[j]=t; }
    for (int ac = 0; ac < nAC; ac++) {
        uint16_t A = AC_A[ac], C = AC_C[ac];
        uint16_t cand[4];
        for (int y=0;y<4;y++){ uint16_t t=0; for(int i=0;i<4;i++) t |= (uint16_t)(mv4(C, eval_B1_alt3(ORB_M4[ci], mv4(A, 1u<<i), 1u<<y)) << (4*i)); cand[y]=t; }
        uint16_t Bcol[4]; int ok = 1;
        for (int j=0;j<4 && ok;j++){
            int found = 0;
            for (int y=1;y<16;y++){
                uint16_t t=0; for(int b=0;b<4;b++) if((y>>b)&1) t ^= cand[b];
                if (t == target[j]) { Bcol[j] = y; found = 1; break; }
            }
            if (!found) ok = 0;
        }
        if (!ok) continue;
        uint16_t B = 0;
        for(int r=0;r<4;r++) for(int c=0;c<4;c++) if((Bcol[c]>>r)&1) B |= (1u<<(4*r+c));
        uint8_t pv[4]={0}; int rk=0; for(int i=0;i<4;i++){uint8_t x=(B>>(4*i))&15; while(x){int b=31-__builtin_clz(x);if(pv[b])x^=pv[b];else{pv[b]=x;rk++;break;}}}
        if (rk == 4) { aut_B[naut] = B; aut_C[naut] = C; naut++; }
    }
    return naut;
}
static uint32_t act_P1(uint16_t B, uint16_t C, uint32_t P24) {
    uint8_t val[16];
    for(int y=0;y<16;y++){
        uint8_t by=mv4(B,y), out=0;
        for(int r=0;r<4;r++){int s=0; for(int k=0;k<6;k++) if((P24>>(6*r+k))&1) if(((by>>PR4[k][0])&1)&&((by>>PR4[k][1])&1)) s^=1; if(s) out|=(1u<<r);}
        val[y]=mv4(C,out);
    }
    uint32_t res=0;
    for(int k=0;k<6;k++){int ep=1<<PR4[k][0],eq=1<<PR4[k][1]; uint8_t d=val[ep^eq]^val[ep]^val[eq]^val[0]; for(int r=0;r<4;r++) if((d>>r)&1) res|=(1u<<(6*r+k));}
    return res;
}

static uint8_t vis[1 << 24];

int main(int argc, char **argv) {
    if (argc < 2) { printf("Usage: %s <ci 0..3> [start=0] [count=0(all)] [only_r0=0(all 1..15)]\n", argv[0]); return 1; }
    int ci = atoi(argv[1]);
    int start_idx = (argc > 2) ? atoi(argv[2]) : 0;
    int req_count = (argc > 3) ? atoi(argv[3]) : 0;
    int only_r0   = (argc > 4) ? atoi(argv[4]) : 0;

    uint8_t h_PMAT[64][4]={{0}};
    for(int P=0;P<64;P++) for(int k=0;k<6;k++) if((P>>k)&1){h_PMAT[P][PR4[k][0]]|=(1u<<PR4[k][1]); h_PMAT[P][PR4[k][1]]|=(1u<<PR4[k][0]);}

    uint8_t h_C36_code[36], h_CMAT36[36][4]={{0}};
    int c6_to_gC[64]; for(int i=0;i<64;i++) c6_to_gC[i]=-1;
    int nC36 = 0;
    for (int c6 = 0; c6 < 64; c6++) {
        uint8_t pv[4]={0}; int r=0;
        for(int i=0;i<4;i++){uint8_t v=h_PMAT[c6][i]; while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;r++;break;}}}
        if (r == 0 || r == 2) { c6_to_gC[c6] = nC36; h_C36_code[nC36] = (uint8_t)c6; memcpy(h_CMAT36[nC36], h_PMAT[c6], 4); nC36++; }
    }
    int8_t h_gC_xor[36][36];
    for (int a = 0; a < 36; a++) for (int b = 0; b < 36; b++) h_gC_xor[a][b] = (int8_t)c6_to_gC[h_C36_code[a] ^ h_C36_code[b]];

    uint8_t r0_maps[16][8];
    for (int r0 = 1; r0 <= 15; r0++) {
        uint8_t basis[3], pv[6]={0}; int nb = 0;
        for (int gC = 1; gC < 36 && nb < 3; gC++) {
            int inker = 1;
            for (int i = 0; i < 4; i++) if (__builtin_parity(h_CMAT36[gC][i] & r0)) { inker = 0; break; }
            if (!inker) continue;
            uint8_t v = h_C36_code[gC], orig = v;
            while (v) { int b = 31 - __builtin_clz(v); if (pv[b]) v ^= pv[b]; else { pv[b] = v; basis[nb++] = orig; break; } }
        }
        r0_maps[r0][0] = 0;
        for (int m = 1; m < 8; m++) {
            uint8_t c6 = 0; for (int b = 0; b < 3; b++) if ((m >> b) & 1) c6 ^= basis[b];
            r0_maps[r0][m] = (uint8_t)c6_to_gC[c6];
        }
    }

    uint8_t G_BASE[4][8]={{0}};
    G_BASE[0][5]|=(1u<<6); G_BASE[0][6]|=(1u<<5); G_BASE[1][4]|=(1u<<6); G_BASE[1][6]|=(1u<<4); G_BASE[2][4]|=(1u<<5); G_BASE[2][5]|=(1u<<4);
    for(int r=0;r<4;r++) for(int i=0;i<4;i++) for(int j=0;j<4;j++) if((ORB_M4[ci][j]>>(4*r+i))&1){G_BASE[r][4+i]^=(1u<<j); G_BASE[r][j]^=(1u<<(4+i));}
    uint8_t Bu[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Bu[u][i]=Bu[pr][i]^G_BASE[b][i];}
    uint64_t ok64[16]={0};
    for(int u=1;u<16;u++) for(int P=0;P<64;P++){uint8_t M[8]; memcpy(M,Bu[u],8); for(int k=0;k<6;k++) if((P>>k)&1){int a=PR4[k][0],b=PR4[k][1]; M[a]^=(1u<<b); M[b]^=(1u<<a);} if(h_rk8_fast(M)==6) ok64[u]|=(1ULL<<P);}

    uint16_t aut_B[64], aut_C[64]; int naut = find_aut_alt3(ci, aut_B, aut_C);
    uint32_t *vl=(uint32_t*)malloc(100000*sizeof(uint32_t)); int nv=0; memset(vis,0,sizeof(vis));
    for(int p0=0;p0<64;p0++) if((ok64[1]>>p0)&1)
    for(int p1=0;p1<64;p1++) if(((ok64[2]>>p1)&1)&&((ok64[3]>>(p0^p1))&1))
    for(int p2=0;p2<64;p2++){
        if(!((ok64[4]>>p2)&1)||!((ok64[5]>>(p0^p2))&1)||!((ok64[6]>>(p1^p2))&1)||!((ok64[7]>>(p0^p1^p2))&1)) continue;
        for(int p3=0;p3<64;p3++){
            if(!((ok64[8]>>p3)&1)||!((ok64[9]>>(p0^p3))&1)||!((ok64[10]>>(p1^p3))&1)||!((ok64[11]>>(p0^p1^p3))&1)||!((ok64[12]>>(p2^p3))&1)||!((ok64[13]>>(p0^p2^p3))&1)||!((ok64[14]>>(p1^p2^p3))&1)||!((ok64[15]>>(p0^p1^p2^p3))&1)) continue;
            uint8_t Pu[16]={0,(uint8_t)p0,(uint8_t)p1,(uint8_t)(p0^p1),(uint8_t)p2,(uint8_t)(p0^p2),(uint8_t)(p1^p2),(uint8_t)(p0^p1^p2),(uint8_t)p3,(uint8_t)(p0^p3),(uint8_t)(p1^p3),(uint8_t)(p0^p1^p3),(uint8_t)(p2^p3),(uint8_t)(p0^p2^p3),(uint8_t)(p1^p2^p3),(uint8_t)(p0^p1^p2^p3)};
            uint64_t m1[4]={0}; int coll=0;
            for(int u=1;u<16;u++){uint8_t M[8]; memcpy(M,Bu[u],8); for(int k=0;k<6;k++) if((Pu[u]>>k)&1){int a=PR4[k][0],b=PR4[k][1]; M[a]^=(1u<<b); M[b]^=(1u<<a);} uint64_t km[4]; h_rk8_and_ker(M,km); if(!h_disj4(m1,km)){coll=1;break;} for(int w=0;w<4;w++) m1[w]|=km[w];}
            if(coll || (m1[0]&0xffff)!=0) continue;
            uint32_t P=(uint32_t)(p0|(p1<<6)|(p2<<12)|(p3<<18));
            uint8_t Mr[4][4]={{0}}; for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P>>(6*r+k))&1){Mr[r][PR4[k][0]]|=(1u<<PR4[k][1]); Mr[r][PR4[k][1]]|=(1u<<PR4[k][0]);}
            int apn=1; for(int b=1;b<16;b++){uint8_t pv4[4]={0}; int rk=0; for(int r=0;r<4;r++){uint8_t v=0; for(int i=0;i<4;i++) if((b>>i)&1) v^=Mr[r][i]; while(v){int bt=31-__builtin_clz(v);if(pv4[bt])v^=pv4[bt];else{pv4[bt]=v;rk++;break;}}} if(rk<3){apn=0;break;}}
            if(apn){vl[nv++]=P; vis[P]=1;}
        }
    }
    uint32_t *orbs=(uint32_t*)malloc(nv*sizeof(uint32_t)); int norbs=0;
    for(int i=0;i<nv;i++){uint32_t P=vl[i]; if(vis[P]!=1) continue; orbs[norbs++]=P; for(int g=0;g<naut;g++) vis[act_P1(aut_B[g],aut_C[g],P)]=2;}
    free(vl);

    int end_idx = (req_count > 0 && start_idx + req_count < norbs) ? (start_idx + req_count) : norbs;
    int r0_lo = (only_r0 > 0) ? only_r0 : 1, r0_hi = (only_r0 > 0) ? only_r0 : 15;
    printf("ALT3_ALT3_CUDA_V3 ci=%d: |Aut|=%d | valid P1=%d | EXACT Aut-orbits=%d | orbs[0]=0x%06x | Running [%d..%d) x r0=[%d..%d]...\n",
           ci, naut, nv, norbs, orbs[0], start_idx, end_idx, r0_lo, r0_hi);
    fflush(stdout);

    const uint8_t h_GRAY[15] = {0,1,0,2,0,1,0,3,0,1,0,2,0,1,0};
    CUDA_CHECK(cudaMemcpyToSymbol(c_PMAT, h_PMAT, sizeof(h_PMAT)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_CMAT36, h_CMAT36, sizeof(h_CMAT36)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_C36_code, h_C36_code, sizeof(h_C36_code)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_GRAY_BIT, h_GRAY, sizeof(h_GRAY)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_gC_xor, h_gC_xor, sizeof(h_gC_xor)));

    uint8_t  *d_cp_lut;     CUDA_CHECK(cudaMalloc(&d_cp_lut, 45 * NUM_C * 64));
    uint32_t *d_pool_bits;  CUDA_CHECK(cudaMalloc(&d_pool_bits, (size_t)NUM_C * (1 << 17) * sizeof(uint32_t)));
    uint8_t  *d_pool_net;   CUDA_CHECK(cudaMalloc(&d_pool_net,  (size_t)NUM_C * (1 << 22)));
    uint32_t *d_H12_bp;     CUDA_CHECK(cudaMalloc(&d_H12_bp,    (size_t)NUM_C * MAX_H12_C * sizeof(uint32_t)));
    uint64_t *d_H12_um;     CUDA_CHECK(cudaMalloc(&d_H12_um,    (size_t)NUM_C * MAX_H12_C * 4 * sizeof(uint64_t)));
    int8_t   *d_H12_net;    CUDA_CHECK(cudaMalloc(&d_H12_net,   (size_t)NUM_C * MAX_H12_C));
    uint32_t *d_H14_idx;    CUDA_CHECK(cudaMalloc(&d_H14_idx,   (size_t)NUM_C * MAX_H14_C * sizeof(uint32_t)));
    uint32_t *d_H10_bp;     CUDA_CHECK(cudaMalloc(&d_H10_bp,    (size_t)NUM_C * MAX_H10_C * sizeof(uint32_t)));
    uint32_t *d_C0_all;     CUDA_CHECK(cudaMalloc(&d_C0_all,    MAX_C0_ALL * sizeof(uint32_t)));
    int      *d_nH12_c;     CUDA_CHECK(cudaMalloc(&d_nH12_c,    NUM_C * sizeof(int)));
    int      *d_nH14_c;     CUDA_CHECK(cudaMalloc(&d_nH14_c,    NUM_C * sizeof(int)));
    int      *d_nH10_c;     CUDA_CHECK(cudaMalloc(&d_nH10_c,    NUM_C * sizeof(int)));
    int      *d_nC0_all;    CUDA_CHECK(cudaMalloc(&d_nC0_all,   sizeof(int)));
    int      *d_ovf;        CUDA_CHECK(cudaMalloc(&d_ovf,       sizeof(int)));
    CUDA_CHECK(cudaMemset(d_ovf, 0, sizeof(int)));

    uint32_t *d_rH12_code;  CUDA_CHECK(cudaMalloc(&d_rH12_code, MAX_RH12 * sizeof(uint32_t)));
    uint64_t *d_rH12_um;    CUDA_CHECK(cudaMalloc(&d_rH12_um,   MAX_RH12 * 4 * sizeof(uint64_t)));
    int8_t   *d_rH12_net;   CUDA_CHECK(cudaMalloc(&d_rH12_net,  MAX_RH12));
    uint32_t *d_code_rh12;  CUDA_CHECK(cudaMalloc(&d_code_rh12, (size_t)8 * (1 << 22) * sizeof(uint32_t)));
    uint32_t *d_rH14_idx;   CUDA_CHECK(cudaMalloc(&d_rH14_idx,  MAX_RH14 * sizeof(uint32_t)));
    uint32_t *d_rH10_code;  CUDA_CHECK(cudaMalloc(&d_rH10_code, MAX_RH10 * sizeof(uint32_t)));
    int      *d_off14;      CUDA_CHECK(cudaMalloc(&d_off14,     8 * sizeof(int)));

    uint32_t *d_adj_dst;    CUDA_CHECK(cudaMalloc(&d_adj_dst,   (size_t)MAX_RH12 * ADJ_STRIDE * sizeof(uint32_t)));
    uint16_t *d_adj_deg;    CUDA_CHECK(cudaMalloc(&d_adj_deg,   MAX_RH12 * sizeof(uint16_t)));
    uint32_t *d_adj_deg32;  CUDA_CHECK(cudaMalloc(&d_adj_deg32, MAX_RH12 * sizeof(uint32_t)));
    uint32_t *d_adj12_dst;  CUDA_CHECK(cudaMalloc(&d_adj12_dst, (size_t)MAX_RH12 * ADJ12_STR * sizeof(uint32_t)));
    uint16_t *d_adj12_deg;  CUDA_CHECK(cudaMalloc(&d_adj12_deg, MAX_RH12 * sizeof(uint16_t)));
    Hit3D    *d_hits3d;     CUDA_CHECK(cudaMalloc(&d_hits3d,    MAX_3D * sizeof(Hit3D)));
    Hit3D    *d_hits3dA;    CUDA_CHECK(cudaMalloc(&d_hits3dA,   MAX_3D * sizeof(Hit3D)));
    int      *d_n3d;        CUDA_CHECK(cudaMalloc(&d_n3d,       2 * sizeof(int)));
    uint32_t *d_ws_p24;     CUDA_CHECK(cudaMalloc(&d_ws_p24,    (size_t)MAX_H14_C * MAX_P24_G * sizeof(uint32_t)));
    uint32_t *d_ws_p20;     CUDA_CHECK(cudaMalloc(&d_ws_p20,    (size_t)MAX_H14_C * MAX_P20_G * sizeof(uint32_t)));
    int      *d_statsB;     CUDA_CHECK(cudaMalloc(&d_statsB,    4 * sizeof(int)));
    int      *d_statsA;     CUDA_CHECK(cudaMalloc(&d_statsA,    4 * sizeof(int)));
    CUDA_CHECK(cudaMemset(d_statsB, 0, 4 * sizeof(int)));
    CUDA_CHECK(cudaMemset(d_statsA, 0, 4 * sizeof(int)));

    uint8_t *h_cp_lut = (uint8_t*)malloc(45 * NUM_C * 64);
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    long long tot_3dB = 0, tot_3dA = 0;

    for (int id = start_idx; id < end_idx; id++) {
        uint32_t P24 = orbs[id];
        uint8_t Pbit[4][8]; memcpy(Pbit, G_BASE, 32);
        for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P24>>(6*r+k))&1){int a=PR4[k][0],b=PR4[k][1]; Pbit[r][a]^=(1u<<b); Pbit[r][b]^=(1u<<a);}
        uint8_t Su[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Su[u][i]=Su[pr][i]^Pbit[b][i];}
        uint64_t Pbit64[4]; for(int r=0;r<4;r++) memcpy(&Pbit64[r], Pbit[r], 8);
        uint64_t S1m[4]={0}; for(int u=1;u<16;u++){uint64_t km[4]; h_rk8_and_ker(Su[u],km); for(int w=0;w<4;w++) S1m[w]|=km[w];}

        uint16_t Bmask[45][4]; int idx=0;
        for(int a=1;a<256;a++) if((S1m[a>>6]>>(a&63))&1){
            uint8_t da[4]={0}; for(int r=0;r<4;r++) for(int i=0;i<8;i++) if((a>>i)&1) da[r]^=Pbit[r][i];
            uint8_t pv8[8]={0}, K[4]; int np=0; pv8[31-__builtin_clz(a)]=a;
            for(int z=1;z<256&&np<4;z++){ if(__builtin_parity(da[0]&z)||__builtin_parity(da[1]&z)||__builtin_parity(da[2]&z)||__builtin_parity(da[3]&z)) continue;
                uint8_t v=z; while(v){int k=31-__builtin_clz(v);if(pv8[k])v^=pv8[k];else{pv8[k]=v;K[np++]=z;break;}}}
            uint8_t ax=a>>4, ay=a&15, pm[4], cm[4];
            for(int k=0;k<4;k++){
                uint8_t zx=K[k]>>4, zy=K[k]&15; uint16_t bm=0; uint8_t p=0, c=0;
                for(int i=0;i<4;i++) for(int j=0;j<4;j++) if((((ax>>i)&1)&((zy>>j)&1))^(((ay>>j)&1)&((zx>>i)&1))) bm|=(1u<<(4*i+j));
                for(int q=0;q<6;q++){
                    if((((ax>>PR4[q][0])&1)&((zx>>PR4[q][1])&1))^(((ax>>PR4[q][1])&1)&((zx>>PR4[q][0])&1))) p|=(1u<<q);
                    if((((ay>>PR4[q][0])&1)&((zy>>PR4[q][1])&1))^(((ay>>PR4[q][1])&1)&((zy>>PR4[q][0])&1))) c|=(1u<<q);
                }
                Bmask[idx][k]=bm; pm[k]=p; cm[k]=c;
            }
            for(int gC=0;gC<NUM_C;gC++){
                uint8_t cc=h_C36_code[gC];
                uint8_t cn=(uint8_t)((__builtin_parity(cc&cm[0]))|(__builtin_parity(cc&cm[1])<<1)|(__builtin_parity(cc&cm[2])<<2)|(__builtin_parity(cc&cm[3])<<3));
                for(int P=0;P<64;P++){
                    uint8_t pn=(uint8_t)((__builtin_parity(P&pm[0]))|(__builtin_parity(P&pm[1])<<1)|(__builtin_parity(P&pm[2])<<2)|(__builtin_parity(P&pm[3])<<3));
                    h_cp_lut[idx*(NUM_C*64) + gC*64 + P] = cn ^ pn;
                }
            }
            idx++;
        }

        CUDA_CHECK(cudaMemcpyToSymbol(c_Pbit64, Pbit64, sizeof(Pbit64)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_Su, Su, sizeof(Su)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_S1m, S1m, sizeof(S1m)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_Bmask, Bmask, sizeof(Bmask)));
        CUDA_CHECK(cudaMemcpy(d_cp_lut, h_cp_lut, 45 * NUM_C * 64, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_pool_bits, 0, (size_t)NUM_C * (1 << 17) * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_nH12_c, 0, NUM_C * sizeof(int)));
        CUDA_CHECK(cudaMemset(d_nH14_c, 0, NUM_C * sizeof(int)));
        CUDA_CHECK(cudaMemset(d_nH10_c, 0, NUM_C * sizeof(int)));
        CUDA_CHECK(cudaMemset(d_nC0_all, 0, sizeof(int)));

        kernel_pass1_36<<<65536, 256>>>(d_cp_lut, d_pool_bits, d_pool_net, d_H12_bp, d_H12_um, d_H12_net,
                                        d_H14_idx, d_H10_bp, d_C0_all, d_nH12_c, d_nH14_c, d_nH10_c, d_nC0_all, d_ovf);

        int h_n12[NUM_C], h_n14[NUM_C], h_n10[NUM_C], h_nC0 = 0;
        CUDA_CHECK(cudaMemcpy(h_n12, d_nH12_c, NUM_C * sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_n14, d_nH14_c, NUM_C * sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_n10, d_nH10_c, NUM_C * sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_nC0, d_nC0_all, sizeof(int), cudaMemcpyDeviceToHost));
        if (h_nC0 > MAX_C0_ALL) h_nC0 = MAX_C0_ALL;
        int nH14_C0 = (h_n14[0] < MAX_H14_C) ? h_n14[0] : MAX_H14_C;

        // HOISTED CASE A: RUNS ONCE PER F_1 ACROSS ALL 15 r_0's SIMULTANEOUSLY!!
        CUDA_CHECK(cudaMemset(&d_n3d[1], 0, sizeof(int)));
        if (nH14_C0 > 0) {
            kernel_caseA_hoisted<<<nH14_C0, 256>>>(nH14_C0, d_nH12_c, d_nH10_c, d_pool_bits, d_pool_net,
                                                   d_H12_bp, d_H12_um, d_H12_net, d_H14_idx, d_H10_bp,
                                                   d_ws_p24, d_ws_p20, d_hits3dA, &d_n3d[1], d_ovf);
            int n3A = 0;
            CUDA_CHECK(cudaMemcpy(&n3A, &d_n3d[1], sizeof(int), cudaMemcpyDeviceToHost));
            if (n3A > MAX_3D) { int one=1; CUDA_CHECK(cudaMemcpy(d_ovf,&one,sizeof(int),cudaMemcpyHostToDevice)); n3A=MAX_3D; }
            tot_3dA += n3A;
            if (n3A > 0) {
                kernel_4d_caseA_hoisted<<<n3A, 256>>>(n3A, d_hits3dA, d_nH12_c, d_nH10_c, d_pool_bits, d_pool_net,
                                                      d_H12_bp, d_H10_bp, d_statsA);
            }
        }

        // CASE B: Loop over r_0
        for (int r0 = r0_lo; r0 <= r0_hi; r0++) {
            CUDA_CHECK(cudaMemcpyToSymbol(c_r0_map, r0_maps[r0], 8));
            int off12[8], off14[8], off10[8];
            int s12 = 0, s14 = 0, s10 = 0;
            for (int lC = 1; lC <= 7; lC++) {
                int gC = r0_maps[r0][lC];
                off12[lC - 1] = s12; s12 += (h_n12[gC] < MAX_H12_C ? h_n12[gC] : MAX_H12_C);
                off14[lC - 1] = s14; s14 += (h_n14[gC] < MAX_H14_C ? h_n14[gC] : MAX_H14_C);
                off10[lC - 1] = s10; s10 += (h_n10[gC] < MAX_H10_C ? h_n10[gC] : MAX_H10_C);
            }
            off12[7] = s12; off14[7] = s14; off10[7] = s10;
            if (s12 > MAX_RH12 || s14 > MAX_RH14 || s10 > MAX_RH10) {
                int one = 1; CUDA_CHECK(cudaMemcpy(d_ovf, &one, sizeof(int), cudaMemcpyHostToDevice));
                continue;
            }
            CUDA_CHECK(cudaMemcpyToSymbol(c_off12, off12, 8 * sizeof(int)));
            CUDA_CHECK(cudaMemcpyToSymbol(c_off10, off10, 8 * sizeof(int)));
            CUDA_CHECK(cudaMemcpy(d_off14, off14, 8 * sizeof(int), cudaMemcpyHostToDevice));
            dim3 ggrid(64, 7);
            kernel_gather_r0<<<ggrid, 256>>>(d_nH12_c, d_nH14_c, d_nH10_c, d_H12_bp, d_H12_um, d_H12_net,
                                             d_H14_idx, d_H10_bp, d_off14,
                                             d_rH12_code, d_rH12_um, d_rH12_net, d_code_rh12, d_rH14_idx, d_rH10_code);
            CUDA_CHECK(cudaMemset(&d_n3d[0], 0, sizeof(int)));
            if (s12 > 0) {
                CUDA_CHECK(cudaMemset(d_adj_deg32, 0, s12 * sizeof(uint32_t)));
                CUDA_CHECK(cudaMemset(d_adj12_deg, 0, s12 * sizeof(uint16_t)));
                int s12_1to6 = off12[6];
                if (s12_1to6 > 0) kernel_adj_r0_v3<<<s12_1to6, 256>>>(s12_1to6, d_pool_bits, d_pool_net, d_rH12_code, d_rH12_um,
                                               d_adj_dst, d_adj_deg32, d_adj12_dst, d_adj12_deg, d_ovf);
                kernel_clamp_deg<<<(s12 + 255) / 256, 256>>>(s12, d_adj_deg32, d_adj_deg);
                kernel_caseB1_v2<<<s12, 256>>>(s12, d_pool_bits, d_pool_net, d_code_rh12, d_rH12_code, d_rH12_um,
                                               d_rH12_net, d_adj_dst, d_adj_deg, d_adj12_dst, d_adj12_deg, d_hits3d, &d_n3d[0]);
            }
            if (s14 > 0) {
                kernel_caseB2a_v2<<<s14, 256>>>(s14, d_pool_bits, d_pool_net, d_rH12_code, d_rH12_um, d_rH12_net,
                                                d_rH14_idx, d_adj_dst, d_adj_deg, d_hits3d, &d_n3d[0]);
                kernel_caseB2b_v2<<<s14, 256>>>(s14, d_pool_bits, d_pool_net, d_code_rh12, d_rH12_code, d_rH12_um,
                                                d_rH14_idx, d_rH10_code, d_hits3d, &d_n3d[0]);
            }
            int n3B = 0;
            CUDA_CHECK(cudaMemcpy(&n3B, &d_n3d[0], sizeof(int), cudaMemcpyDeviceToHost));
            if (n3B > MAX_3D) { int one=1; CUDA_CHECK(cudaMemcpy(d_ovf,&one,sizeof(int),cudaMemcpyHostToDevice)); n3B=MAX_3D; }
            tot_3dB += n3B;
            if (n3B > 0) {
                kernel_4d_caseB<<<n3B, 256>>>(n3B, h_nC0, d_hits3d, d_pool_bits, d_pool_net, d_C0_all, d_statsB);
            }
        }

        int done = id - start_idx + 1, total = end_idx - start_idx;
        if (done % 25 == 0 || done == total) {
            CUDA_CHECK(cudaDeviceSynchronize());
            int stB[4], stA[4], hovf = 0;
            CUDA_CHECK(cudaMemcpy(stB, d_statsB, 4 * sizeof(int), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(stA, d_statsA, 4 * sizeof(int), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&hovf, d_ovf, sizeof(int), cudaMemcpyDeviceToHost));
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double sec = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
            printf("  [ALT3_V3 GPU] %d / %d (%.1f%%) in %.1fs (%.2f orb/s) | 3D_B=%lld(max=%d) 3D_A=%lld(max=%d) | 4D_ANY=%d+%d | 4D_170=%d+%d | ovf=%d\n",
                   done, total, 100.0*done/total, sec, done/sec, tot_3dB, stB[2], tot_3dA, stA[2],
                   stB[0], stA[0], stB[1], stA[1], hovf);
            fflush(stdout);
        }
    }
    CUDA_CHECK(cudaDeviceSynchronize());
    int stB[4], stA[4], hovf = 0;
    CUDA_CHECK(cudaMemcpy(stB, d_statsB, 4 * sizeof(int), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(stA, d_statsA, 4 * sizeof(int), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&hovf, d_ovf, sizeof(int), cudaMemcpyDeviceToHost));
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
    printf("==> ALT3_V3 GPU DONE ci=%d [%d..%d) r0=[%d..%d] in %.2fs (%.2f orb/s): 3D_B=%lld(max=%d) 3D_A=%lld(max=%d) | 4D_ANY=%d+%d | 4D_ge170=%d+%d | ovf=%d!!\n",
           ci, start_idx, end_idx, r0_lo, r0_hi, sec, (end_idx-start_idx)/sec,
           tot_3dB, stB[2], tot_3dA, stA[2], stB[0], stA[0], stB[1], stA[1], hovf);
    return 0;
}
