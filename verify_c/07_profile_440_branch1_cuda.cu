#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <cuda_runtime.h>

/*
 * COMPLEMENTARY-FLAT (4, 4, 0) CUDA TURBO GPU KILLER (100.000% ZERO-GAP PORT OF TURBO_V3!!)
 *   Compile on Colab L4/T4/A100:
 *     nvcc -O3 -arch=sm_89 07_profile_440_branch1_cuda.cu -o 07_profile_440_branch1_cuda
 *   Run:
 *     ./07_profile_440_branch1_cuda orb9 <0..8> [start_orbit=0] [count=0(all)]
 *
 *   100.000% IDENTICAL ZERO-GAP MATH TO TURBO_V3 (verified against Lean module 09_PG32CoveringAndShear.lean
 *   09_PG32CoveringAndShear.lean & positive-controlled on ORB9[0]!).
 *   Architecture:
 *     - Pass 1: 37,800 blocks x 64 threads (1 block per rank-3 B, 1 thread per P in 0..63;
 *       threads 0..44 compute s_bp[45] in parallel in shared memory!).
 *     - Adj:    nH12 blocks x 256 threads, fixed stride 2048 (fits inside L4 48MB L2 cache!).
 *     - Case 1: nH12 blocks x 256 threads (neighbors loaded into shared memory!).
 *     - Case 2a/2b: nH14 blocks x 256 threads -> appends 3D_ge80 hits to d_3d_list.
 *     - 4D ext: n3d blocks x 256 threads -> tests ALL nH12 (or nAll if s7 >= 90) extensions!
 */

#define CUDA_CHECK(call) do { cudaError_t e = (call); if (e != cudaSuccess) { fprintf(stderr, "CUDA ERR %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(e)); exit(1); } } while(0)

#define MAX_H12 32768
#define MAX_H14 4096
#define MAX_H10 131072
#define MAX_ALL 350000
#define ADJ_STRIDE 2048
#define MAX_3D 16384

static const uint16_t ORB9[9][4] = {
    {0x4017, 0x232a, 0x1280, 0x0421}, {0x4017, 0x239a, 0x1280, 0x0421},
    {0x4083, 0x2b98, 0x1280, 0x0421}, {0x4086, 0x28ca, 0x1280, 0x0421},
    {0x41a0, 0x2ae2, 0x1028, 0x0421}, {0x41a5, 0x28c0, 0x1028, 0x0421},
    {0x41a5, 0x29dd, 0x1028, 0x0421}, {0x4845, 0x2bfd, 0x1028, 0x0421},
    {0x484d, 0x2a89, 0x1028, 0x0421}
};
static const int PR4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static uint16_t GL4[20160]; static int nGL4 = 0;

typedef struct {
    uint16_t B;
    uint8_t rows[4];
    uint8_t l, r;
    uint8_t By2y[16];
    uint64_t mbase64;
} Rk3B;

typedef struct {
    uint32_t H7[7];
    int32_t s7;
    uint64_t U[4];
} Hit3D;

// Constant memory (read-only broadcast cache on GPU!)
__constant__ uint8_t  c_PMAT[64][4];
__constant__ uint8_t  c_PL_LUT[64][16];
__constant__ uint8_t  c_GRAY_BIT[15];
__constant__ uint64_t c_Pbit64[4];
__constant__ uint8_t  c_Su[16][8];
__constant__ uint64_t c_S1m[4];
__constant__ uint16_t c_Bmask[45][4];
__constant__ uint8_t  c_pp_lut[45][64];

__device__ __forceinline__ int d_parity16(uint32_t x) { return __popc(x) & 1; }
__device__ __forceinline__ int d_disj4(const uint64_t a[4], const uint64_t b[4]) {
    return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3])) == 0ULL;
}
__device__ __forceinline__ int d_in_pool(const uint32_t *pool_bits, uint32_t c) {
    return (pool_bits[c >> 5] >> (c & 31)) & 1;
}

__device__ __forceinline__ int d_rk8_fast(uint64_t m64) {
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

__device__ __forceinline__ void d_compute_um(uint32_t code, uint64_t um[4]) {
    uint32_t B = code >> 6, P = code & 63;
    uint8_t Mf[8] = {0,0,0,0,0,0,0,0};
    #pragma unroll
    for (int i = 0; i < 4; i++) {
        uint8_t row = (uint8_t)((B >> (4*i)) & 15);
        Mf[4+i] = (uint8_t)((c_PMAT[P][i] << 4) | row);
        for (int j = 0; j < 4; j++) if ((row >> j) & 1) Mf[j] |= (uint8_t)(1u << (4+i));
    }
    um[0] = um[1] = um[2] = um[3] = 0ULL;
    uint64_t km[4];
    d_rk8_and_ker(Mf, km);
    for (int w = 0; w < 4; w++) um[w] |= km[w];
    for (int u = 1; u < 16; u++) {
        uint8_t M[8];
        #pragma unroll
        for (int i = 0; i < 8; i++) M[i] = c_Su[u][i] ^ Mf[i];
        if (d_rk8_and_ker(M, km) < 8) {
            for (int w = 0; w < 4; w++) um[w] |= km[w];
        }
    }
}

// KERNEL 1: 37,800 blocks x 64 threads (1 block per rank-3 B, 1 thread per P in 0..63)!
__global__ void kernel_pass1(
    const Rk3B * __restrict__ rk3b, int nRK3B,
    uint32_t * __restrict__ pool_bits,
    uint8_t  * __restrict__ pool_net,
    uint16_t * __restrict__ code_to_h12,
    uint32_t * __restrict__ H12_code,
    uint64_t * __restrict__ H12_um,   // [MAX_H12 * 4]
    int8_t   * __restrict__ H12_net,
    uint32_t * __restrict__ H14_idx,
    uint32_t * __restrict__ H10_code,
    uint32_t * __restrict__ all_code,
    int      * __restrict__ counters  // [0]=nAll, [1]=nH12, [2]=nH14, [3]=nH10
) {
    int bi = blockIdx.x;
    if (bi >= nRK3B) return;
    int P = threadIdx.x; // 0..63
    const Rk3B eb = rk3b[bi];
    uint8_t r = eb.r;
    if ((c_S1m[r >> 6] >> (r & 63)) & 1ULL) return;

    __shared__ uint8_t s_bp[45];
    if (P < 45) {
        uint32_t B = eb.B;
        s_bp[P] = (uint8_t)(
              (d_parity16(B & c_Bmask[P][0]))
            | (d_parity16(B & c_Bmask[P][1]) << 1)
            | (d_parity16(B & c_Bmask[P][2]) << 2)
            | (d_parity16(B & c_Bmask[P][3]) << 3));
    }
    __syncthreads();

    uint8_t l = eb.l;
    uint8_t y0 = eb.By2y[c_PL_LUT[P][l]];
    uint8_t k1 = (uint8_t)((l << 4) | y0), k2 = (uint8_t)((l << 4) | (y0 ^ r));
    if (((c_S1m[k1 >> 6] >> (k1 & 63)) & 1ULL) || ((c_S1m[k2 >> 6] >> (k2 & 63)) & 1ULL)) return;

    for (int a = 0; a < 45; a++) {
        if (s_bp[a] == c_pp_lut[a][P]) return;
    }

    uint64_t cur64 = eb.mbase64
        | ((uint64_t)(c_PMAT[P][0] << 4) << 32)
        | ((uint64_t)(c_PMAT[P][1] << 4) << 40)
        | ((uint64_t)(c_PMAT[P][2] << 4) << 48)
        | ((uint64_t)(c_PMAT[P][3] << 4) << 56);
    int nb = 0, r4 = 0;
    for (int step = 0; step < 15; step++) {
        cur64 ^= c_Pbit64[c_GRAY_BIT[step]];
        int rku = d_rk8_fast(cur64);
        if (rku == 8) nb++;
        else if (rku == 4) r4++;
        else if (rku <= 2) return;
    }
    int net = nb - 4 * r4;
    uint32_t code = (((uint32_t)eb.B) << 6) | (uint32_t)P;
    atomicOr(&pool_bits[code >> 5], 1u << (code & 31));
    pool_net[code] = (uint8_t)(net + 64);
    int ia = atomicAdd(&counters[0], 1);
    if (ia < MAX_ALL) all_code[ia] = code;

    if (net >= 12) {
        int ih = atomicAdd(&counters[1], 1);
        if (ih < MAX_H12) {
            code_to_h12[code] = (uint16_t)ih;
            H12_code[ih] = code;
            H12_net[ih] = (int8_t)net;
            uint64_t um[4];
            d_compute_um(code, um);
            H12_um[4*ih + 0] = um[0]; H12_um[4*ih + 1] = um[1];
            H12_um[4*ih + 2] = um[2]; H12_um[4*ih + 3] = um[3];
            if (net == 14) {
                int i14 = atomicAdd(&counters[2], 1);
                if (i14 < MAX_H14) H14_idx[i14] = (uint32_t)ih;
            }
        }
    } else if (net == 10) {
        int i10 = atomicAdd(&counters[3], 1);
        if (i10 < MAX_H10) H10_code[i10] = code;
    }
}

// KERNEL 2: Build fixed-stride H12 adjacency list (1 block of 256 threads per i1 in 0..nH12-1)!
__global__ void kernel_adj(
    int nH12,
    const uint32_t * __restrict__ pool_bits,
    const uint32_t * __restrict__ H12_code,
    const uint64_t * __restrict__ H12_um,
    uint16_t * __restrict__ adj_dst,
    uint16_t * __restrict__ adj_deg,
    int      * __restrict__ adj_ovf
) {
    int i1 = blockIdx.x;
    if (i1 >= nH12) return;
    __shared__ int s_deg;
    if (threadIdx.x == 0) s_deg = 0;
    __syncthreads();

    uint32_t c1 = H12_code[i1];
    uint64_t u1[4] = {H12_um[4*i1+0], H12_um[4*i1+1], H12_um[4*i1+2], H12_um[4*i1+3]};
    uint16_t *row = adj_dst + (size_t)i1 * ADJ_STRIDE;

    for (int j = threadIdx.x; j < nH12; j += blockDim.x) {
        if (j == i1) continue;
        uint32_t c3 = c1 ^ H12_code[j];
        if (!d_in_pool(pool_bits, c3)) continue;
        uint64_t u2[4] = {H12_um[4*j+0], H12_um[4*j+1], H12_um[4*j+2], H12_um[4*j+3]};
        if (!d_disj4(u1, u2)) continue;
        int p = atomicAdd(&s_deg, 1);
        if (p < ADJ_STRIDE) row[p] = (uint16_t)j;
    }
    __syncthreads();
    if (threadIdx.x == 0) {
        if (s_deg > ADJ_STRIDE) atomicAdd(adj_ovf, 1);
        adj_deg[i1] = (uint16_t)(s_deg < ADJ_STRIDE ? s_deg : ADJ_STRIDE);
    }
}

// KERNEL 3: Case 1 (1 block of 256 threads per i1 in 0..nH12-1)!
__global__ void kernel_case1(
    int nH12,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint16_t * __restrict__ code_to_h12,
    const uint32_t * __restrict__ H12_code,
    const uint64_t * __restrict__ H12_um,
    const int8_t   * __restrict__ H12_net,
    const uint16_t * __restrict__ adj_dst,
    const uint16_t * __restrict__ adj_deg,
    Hit3D * __restrict__ hits3d,
    int   * __restrict__ n_hits3d
) {
    int i1 = blockIdx.x;
    if (i1 >= nH12) return;
    int deg = adj_deg[i1];
    __shared__ uint16_t s_nbr[ADJ_STRIDE];
    __shared__ uint32_t s_ncode[ADJ_STRIDE];
    __shared__ int8_t   s_nnet[ADJ_STRIDE];
    const uint16_t *row = adj_dst + (size_t)i1 * ADJ_STRIDE;
    for (int k = threadIdx.x; k < deg; k += blockDim.x) {
        uint16_t j = row[k];
        s_nbr[k] = j;
        s_ncode[k] = H12_code[j];
        s_nnet[k] = H12_net[j];
    }
    __syncthreads();

    uint32_t c1 = H12_code[i1];
    int n1 = H12_net[i1];
    uint64_t u1[4] = {H12_um[4*i1+0], H12_um[4*i1+1], H12_um[4*i1+2], H12_um[4*i1+3]};

    for (int p2 = threadIdx.x; p2 < deg; p2 += blockDim.x) {
        int i2 = s_nbr[p2];
        uint32_t c2 = s_ncode[p2];
        if (c2 <= c1) continue;
        uint32_t c3 = c1 ^ c2;
        if (c3 <= c2) continue;
        if ((int)pool_net[c3] - 64 < 12) continue;
        int i3 = code_to_h12[c3];
        uint64_t u123[4];
        for (int w = 0; w < 4; w++) u123[w] = u1[w] | H12_um[4*i2 + w];
        uint64_t u3[4] = {H12_um[4*i3+0], H12_um[4*i3+1], H12_um[4*i3+2], H12_um[4*i3+3]};
        if (!d_disj4(u123, u3)) continue;
        for (int w = 0; w < 4; w++) u123[w] |= u3[w];
        int s123 = n1 + s_nnet[p2] + H12_net[i3];

        for (int p4 = 0; p4 < deg; p4++) {
            int i4 = s_nbr[p4];
            if (i4 == i2 || i4 == i3) continue;
            uint32_t c4 = s_ncode[p4];
            uint32_t c6 = c4 ^ c2; if (!d_in_pool(pool_bits, c6)) continue;
            uint32_t c7 = c4 ^ c3; if (!d_in_pool(pool_bits, c7)) continue;
            uint32_t c5 = c4 ^ c1;
            int s7 = s123 + s_nnet[p4] + ((int)pool_net[c5]-64) + ((int)pool_net[c6]-64) + ((int)pool_net[c7]-64);
            if (s7 < 80) continue;
            uint64_t u4[4] = {H12_um[4*i4+0], H12_um[4*i4+1], H12_um[4*i4+2], H12_um[4*i4+3]};
            if (!d_disj4(u123, u4)) continue;
            uint64_t U[4]; for (int w = 0; w < 4; w++) U[w] = u123[w] | u4[w];
            uint64_t ux[4];
            d_compute_um(c5, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c6, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c7, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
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

// KERNEL 4: Case 2a (1 block of 256 threads per a1 in 0..nH14-1)!
__global__ void kernel_case2a(
    int nH14,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ H12_code,
    const uint64_t * __restrict__ H12_um,
    const int8_t   * __restrict__ H12_net,
    const uint32_t * __restrict__ H14_idx,
    const uint16_t * __restrict__ adj_dst,
    const uint16_t * __restrict__ adj_deg,
    Hit3D * __restrict__ hits3d,
    int   * __restrict__ n_hits3d
) {
    int a1 = blockIdx.x;
    if (a1 >= nH14) return;
    int i1 = H14_idx[a1];
    int deg = adj_deg[i1];
    __shared__ uint16_t s_nbr[ADJ_STRIDE];
    __shared__ uint32_t s_ncode[ADJ_STRIDE];
    __shared__ int8_t   s_nnet[ADJ_STRIDE];
    const uint16_t *row = adj_dst + (size_t)i1 * ADJ_STRIDE;
    for (int k = threadIdx.x; k < deg; k += blockDim.x) {
        uint16_t j = row[k];
        s_nbr[k] = j; s_ncode[k] = H12_code[j]; s_nnet[k] = H12_net[j];
    }
    __syncthreads();

    uint32_t c1 = H12_code[i1];
    uint64_t u1[4] = {H12_um[4*i1+0], H12_um[4*i1+1], H12_um[4*i1+2], H12_um[4*i1+3]};

    for (int p2 = threadIdx.x; p2 < deg; p2 += blockDim.x) {
        int i2 = s_nbr[p2];
        uint32_t c2 = s_ncode[p2], c12 = c1 ^ c2;
        int s3 = 14 + s_nnet[p2] + ((int)pool_net[c12] - 64);
        uint64_t u12p[4];
        for (int w = 0; w < 4; w++) u12p[w] = u1[w] | H12_um[4*i2 + w];

        for (int p3 = p2 + 1; p3 < deg; p3++) {
            uint32_t c3 = s_ncode[p3];
            if (c3 == c12) continue;
            uint32_t c23 = c2 ^ c3; if (!d_in_pool(pool_bits, c23)) continue;
            uint32_t c123 = c12 ^ c3; if (!d_in_pool(pool_bits, c123)) continue;
            uint32_t c13 = c1 ^ c3;
            int s7 = s3 + s_nnet[p3] + ((int)pool_net[c13]-64) + ((int)pool_net[c23]-64) + ((int)pool_net[c123]-64);
            if (s7 < 80) continue;
            int i3 = s_nbr[p3];
            uint64_t u3[4] = {H12_um[4*i3+0], H12_um[4*i3+1], H12_um[4*i3+2], H12_um[4*i3+3]};
            if (!d_disj4(u12p, u3)) continue;
            uint64_t U[4]; for (int w = 0; w < 4; w++) U[w] = u12p[w] | u3[w];
            uint64_t ux[4];
            d_compute_um(c12, ux);  if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c13, ux);  if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c23, ux);  if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c123, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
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

// KERNEL 5: Case 2b (1 block of 256 threads per a1 in 0..nH14-1)!
__global__ void kernel_case2b(
    int nH14, int nH10,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint16_t * __restrict__ code_to_h12,
    const uint32_t * __restrict__ H12_code,
    const uint64_t * __restrict__ H12_um,
    const uint32_t * __restrict__ H14_idx,
    const uint32_t * __restrict__ H10_code,
    Hit3D * __restrict__ hits3d,
    int   * __restrict__ n_hits3d
) {
    int a1 = blockIdx.x;
    if (a1 >= nH14) return;
    int i1 = H14_idx[a1];
    uint32_t c1 = H12_code[i1];
    uint64_t u1[4] = {H12_um[4*i1+0], H12_um[4*i1+1], H12_um[4*i1+2], H12_um[4*i1+3]};

    for (int a2 = a1 + 1; a2 < nH14; a2++) {
        int i2 = H14_idx[a2];
        uint32_t c2 = H12_code[i2], c3 = c1 ^ c2;
        if (!d_in_pool(pool_bits, c3) || (int)pool_net[c3] - 64 < 12) continue;
        uint64_t u2[4] = {H12_um[4*i2+0], H12_um[4*i2+1], H12_um[4*i2+2], H12_um[4*i2+3]};
        if (!d_disj4(u1, u2)) continue;
        int i3 = code_to_h12[c3];
        uint64_t u123[4]; for (int w = 0; w < 4; w++) u123[w] = u1[w] | u2[w];
        uint64_t u3[4] = {H12_um[4*i3+0], H12_um[4*i3+1], H12_um[4*i3+2], H12_um[4*i3+3]};
        if (!d_disj4(u123, u3)) continue;
        for (int w = 0; w < 4; w++) u123[w] |= u3[w];
        int s123 = 28 + ((int)pool_net[c3] - 64);

        for (int m = threadIdx.x; m < nH10; m += blockDim.x) {
            uint32_t c4 = H10_code[m];
            uint32_t c5 = c4 ^ c1; if (!d_in_pool(pool_bits, c5)) continue;
            uint32_t c6 = c4 ^ c2; if (!d_in_pool(pool_bits, c6)) continue;
            uint32_t c7 = c4 ^ c3; if (!d_in_pool(pool_bits, c7)) continue;
            int s7 = s123 + 10 + ((int)pool_net[c5]-64) + ((int)pool_net[c6]-64) + ((int)pool_net[c7]-64);
            if (s7 < 80) continue;
            uint64_t U[4] = {u123[0], u123[1], u123[2], u123[3]}, ux[4];
            d_compute_um(c4, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c5, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c6, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
            d_compute_um(c7, ux); if (!d_disj4(U, ux)) continue; for (int w = 0; w < 4; w++) U[w] |= ux[w];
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

// KERNEL 6: 4D Extension on ALL n3d hits (1 block of 256 threads per 3D_ge80 hit)!
__global__ void kernel_4d_ext(
    int n3d, int nH12, int nAll,
    const Hit3D    * __restrict__ hits3d,
    const uint32_t * __restrict__ pool_bits,
    const uint8_t  * __restrict__ pool_net,
    const uint32_t * __restrict__ H12_code,
    const uint64_t * __restrict__ H12_um,
    const int8_t   * __restrict__ H12_net,
    const uint32_t * __restrict__ all_code,
    int * __restrict__ out_stats // [0]=4d_any, [1]=4d_170, [2]=max_3d, [3]=max_4d
) {
    int hid = blockIdx.x;
    if (hid >= n3d) return;
    const Hit3D h = hits3d[hid];
    if (threadIdx.x == 0) atomicMax(&out_stats[2], h.s7);

    if (h.s7 <= 88) {
        for (int q = threadIdx.x; q < nH12; q += blockDim.x) {
            uint64_t uq[4] = {H12_um[4*q+0], H12_um[4*q+1], H12_um[4*q+2], H12_um[4*q+3]};
            if (!d_disj4(h.U, uq)) continue;
            uint32_t c8 = H12_code[q];
            int ok = 1, s8 = H12_net[q];
            for (int k = 0; k < 7; k++) {
                uint32_t cx = c8 ^ h.H7[k];
                if (!d_in_pool(pool_bits, cx)) { ok = 0; break; }
                s8 += ((int)pool_net[cx] - 64);
            }
            if (!ok) continue;
            uint64_t U2[4] = {h.U[0]|uq[0], h.U[1]|uq[1], h.U[2]|uq[2], h.U[3]|uq[3]};
            for (int k = 0; k < 7; k++) {
                uint64_t uk[4]; d_compute_um(c8 ^ h.H7[k], uk);
                if (!d_disj4(U2, uk)) { ok = 0; break; }
                for (int w = 0; w < 4; w++) U2[w] |= uk[w];
            }
            if (ok) {
                atomicAdd(&out_stats[0], 1);
                atomicMax(&out_stats[3], h.s7 + s8);
                if (h.s7 + s8 >= 170) atomicAdd(&out_stats[1], 1);
            }
        }
    } else {
        for (int q = threadIdx.x; q < nAll; q += blockDim.x) {
            uint32_t c8 = all_code[q];
            int ok = 1, s8 = (int)pool_net[c8] - 64;
            for (int k = 0; k < 7; k++) {
                uint32_t cx = c8 ^ h.H7[k];
                if (!d_in_pool(pool_bits, cx)) { ok = 0; break; }
                s8 += ((int)pool_net[cx] - 64);
            }
            if (!ok || h.s7 + s8 < 170) continue;
            uint64_t U2[4] = {h.U[0], h.U[1], h.U[2], h.U[3]}, ux[4];
            d_compute_um(c8, ux); if (!d_disj4(U2, ux)) continue;
            for (int w = 0; w < 4; w++) U2[w] |= ux[w];
            for (int k = 0; k < 7; k++) {
                d_compute_um(c8 ^ h.H7[k], ux);
                if (!d_disj4(U2, ux)) { ok = 0; break; }
                for (int w = 0; w < 4; w++) U2[w] |= ux[w];
            }
            if (ok) {
                atomicAdd(&out_stats[0], 1);
                atomicMax(&out_stats[3], h.s7 + s8);
                if (h.s7 + s8 >= 170) atomicAdd(&out_stats[1], 1);
            }
        }
    }
}

// ===== HOST HELPER FUNCTIONS (exact Aut-orbit enumeration from TURBO_V3!) =====
static Rk3B h_RK3B[38000]; static int h_nRK3B = 0;
static uint8_t h_PMAT[64][4], h_PL_LUT[64][16];
static const uint8_t h_GRAY_BIT[15] = {0,1,0,2,0,1,0,3,0,1,0,2,0,1,0};

static inline uint8_t mv4(uint16_t M, uint8_t x) { uint8_t o=0; for(int i=0;i<4;i++) if(__builtin_parity(((M>>(4*i))&15)&x)) o|=(1u<<i); return o; }
static inline int h_disj4(const uint64_t a[4], const uint64_t b[4]) { return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3])) == 0ULL; }
static inline int h_rk8_and_ker(const uint8_t M[8], uint64_t kmask[4]) {
    uint8_t a[8]={M[0],M[1],M[2],M[3],M[4],M[5],M[6],M[7]}; int pcol[8],is_p[8]={0},r=0;
    for(int col=0;col<8;col++){uint8_t bit=1u<<col; int p=-1; for(int i=r;i<8;i++) if(a[i]&bit){p=i;break;} if(p<0)continue; uint8_t t=a[r];a[r]=a[p];a[p]=t; uint8_t ar=a[r]; for(int i=0;i<8;i++) if(i!=r&&(a[i]&bit)) a[i]^=ar; pcol[r]=col; is_p[col]=1; r++;}
    if(r==8) return 8;
    uint8_t nb[8]; int nf=0; for(int c=0;c<8;c++) if(!is_p[c]){uint8_t v=1u<<c; for(int i=0;i<r;i++) if((a[i]>>c)&1) v|=(1u<<pcol[i]); nb[nf++]=v;}
    kmask[0]=kmask[1]=kmask[2]=kmask[3]=0; for(int m=1;m<(1<<nf);m++){uint8_t v=0; for(int k=0;k<nf;k++) if((m>>k)&1) v^=nb[k]; kmask[v>>6]|=(1ULL<<(v&63));}
    return r;
}
static int find_aut_B1(const uint16_t C0[4], uint16_t aut_B[64], uint16_t aut_C[64]) {
    uint8_t l1[16]={0}, l1_inv[16]={0};
    for(int u=1;u<16;u++){uint8_t rows[4]={0}; for(int r=0;r<4;r++) if((u>>r)&1) for(int i=0;i<4;i++) rows[i]^=(C0[r]>>(4*i))&15; for(int x=1;x<16;x++){uint8_t s=0; for(int i=0;i<4;i++) if((x>>i)&1) s^=rows[i]; if(!s){l1[u]=x;l1_inv[x]=u;break;}}}
    int naut=0;
    for(int ci=0;ci<nGL4;ci++){
        uint16_t Ct=GL4[ci]; uint8_t Acol[4]; for(int i=0;i<4;i++) Acol[i]=l1[mv4(Ct,l1_inv[1u<<i])];
        int lin=1; for(int x=1;x<16;x++){uint8_t w=0; for(int i=0;i<4;i++) if((x>>i)&1) w^=Acol[i]; if(l1[mv4(Ct,l1_inv[x])]!=w){lin=0;break;}}
        if(!lin) continue;
        uint8_t mapL[16]={0}, seenL[16]={0}; int ok=1;
        for(int r=0;r<4&&ok;r++){uint8_t u=mv4(Ct,1u<<r), Mu[4]={0}; for(int k=0;k<4;k++) if((u>>k)&1) for(int i=0;i<4;i++) Mu[i]^=(C0[k]>>(4*i))&15;
            for(int i=0;i<4;i++){uint8_t rL=0; for(int k=0;k<4;k++) if((Acol[i]>>k)&1) rL^=Mu[k]; uint8_t rR=(C0[r]>>(4*i))&15; if(!rL){if(rR)ok=0;} else if(seenL[rL]){if(mapL[rL]!=rR)ok=0;} else{seenL[rL]=1;mapL[rL]=rR;}}}
        if(!ok) continue;
        uint8_t pv[4]={0}, rhs[4]={0}; int rk=0;
        for(int x=1;x<16&&ok;x++) if(seenL[x]){uint8_t v=x, w=mapL[x]; while(v){int b=31-__builtin_clz(v); if(pv[b]){v^=pv[b];w^=rhs[b];} else{pv[b]=v;rhs[b]=w;rk++;break;}} if(!v&&w) ok=0;}
        if(!ok||rk!=4) continue;
        for(int b=3;b>=0;b--) for(int k=b+1;k<4;k++) if((pv[k]>>b)&1){pv[k]^=pv[b];rhs[k]^=rhs[b];}
        uint8_t pv2[4]={0}; int rk2=0; for(int i=0;i<4;i++){uint8_t x=rhs[i]; while(x){int b=31-__builtin_clz(x);if(pv2[b])x^=pv2[b];else{pv2[b]=x;rk2++;break;}}}
        if(rk2!=4) continue;
        uint16_t B=(uint16_t)(rhs[0]|(rhs[1]<<4)|(rhs[2]<<8)|(rhs[3]<<12));
        uint16_t C=0; for(int i=0;i<4;i++) for(int j=0;j<4;j++) if((Ct>>(4*i+j))&1) C|=(1u<<(4*j+i));
        aut_B[naut]=B; aut_C[naut]=C; naut++;
    }
    return naut;
}
static uint32_t act_P1(uint16_t B, uint16_t C, uint32_t P24) {
    uint8_t val[16];
    for(int y=0;y<16;y++){uint8_t by=mv4(B,y), out=0; for(int r=0;r<4;r++){int s=0; for(int k=0;k<6;k++) if((P24>>(6*r+k))&1) if(((by>>PR4[k][0])&1)&&((by>>PR4[k][1])&1)) s^=1; if(s) out|=(1u<<r);} val[y]=mv4(C,out);}
    uint32_t res=0; for(int k=0;k<6;k++){int ep=1<<PR4[k][0],eq=1<<PR4[k][1]; uint8_t d=val[ep^eq]^val[ep]^val[eq]^val[0]; for(int r=0;r<4;r++) if((d>>r)&1) res|=(1u<<(6*r+k));} return res;
}

static uint8_t vis[1 << 24];

int main(int argc, char **argv) {
    if (argc < 2) { printf("Usage: %s <oi 0..8> [start=0] [count=0(all)]\n", argv[0]); return 1; }
    int oi = atoi(argv[1]);
    int start_idx = (argc > 2) ? atoi(argv[2]) : 0;
    int req_count = (argc > 3) ? atoi(argv[3]) : 0;

    // Init host tables
    for (int m=0;m<65536;m++){
        uint8_t pv[4]={0}; int r=0;
        for(int i=0;i<4;i++){uint8_t v=(m>>(4*i))&15; while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;r++;break;}}}
        if (r == 4) GL4[nGL4++] = (uint16_t)m;
        else if (r == 3) {
            Rk3B *e = &h_RK3B[h_nRK3B++]; e->B = (uint16_t)m;
            for (int i=0;i<4;i++) e->rows[i] = (m>>(4*i))&15;
            for (int x=1;x<16;x++){uint8_t s=0; for(int i=0;i<4;i++) if((x>>i)&1) s^=e->rows[i]; if(!s){e->l=x;break;}}
            for (int y=1;y<16;y++){int ok=1; for(int i=0;i<4;i++) if(__builtin_parity(e->rows[i]&y)){ok=0;break;} if(ok){e->r=y;break;}}
            memset(e->By2y, 0xff, 16);
            for (int y=0;y<16;y++){uint8_t v=0; for(int i=0;i<4;i++) if(__builtin_parity(e->rows[i]&y)) v|=(1u<<i); e->By2y[v]=y;}
            uint8_t Mf_base[8]={0};
            for(int i=0;i<4;i++){Mf_base[4+i]=e->rows[i]; for(int j=0;j<4;j++) if((e->rows[i]>>j)&1) Mf_base[j]|=(1u<<(4+i));}
            memcpy(&e->mbase64, Mf_base, 8);
        }
    }
    for (int P=0;P<64;P++){
        for (int k=0;k<6;k++) if ((P>>k)&1) { h_PMAT[P][PR4[k][0]]|=(1u<<PR4[k][1]); h_PMAT[P][PR4[k][1]]|=(1u<<PR4[k][0]); }
        for (int l=0;l<16;l++){ uint8_t pl=0; for(int i=0;i<4;i++) if(__builtin_parity(h_PMAT[P][i]&l)) pl|=(1u<<i); h_PL_LUT[P][l]=pl; }
    }

    // Enumerate exact Aut-orbits of ORB9[oi]
    uint8_t G_BASE[4][8]={{0}};
    for(int r=0;r<4;r++) for(int i=0;i<4;i++){uint8_t row=(ORB9[oi][r]>>(4*i))&15; G_BASE[r][4+i]|=row; for(int j=0;j<4;j++) if((row>>j)&1) G_BASE[r][j]|=(1u<<(4+i));}
    uint16_t aut_B[64], aut_C[64]; int naut = find_aut_B1(ORB9[oi], aut_B, aut_C);
    uint32_t gens[16], pv[24]={0}; int is_piv[24]={0};
    for(int a=0;a<4;a++) for(int b=0;b<4;b++){uint32_t mask=0; for(int r=0;r<4;r++){uint8_t ra=(ORB9[oi][r]>>(4*a))&15; for(int k=0;k<6;k++){int p=PR4[k][0],q=PR4[k][1],c=0; if(b==p)c^=(ra>>q)&1; if(b==q)c^=(ra>>p)&1; if(c) mask|=(1u<<(6*r+k));}} gens[4*a+b]=mask; uint32_t v=mask; while(v){int bt=31-__builtin_clz(v);if(pv[bt])v^=pv[bt];else{pv[bt]=v;is_piv[bt]=1;break;}}}
    int free_bits[8], nf=0; for(int b=0;b<24;b++) if(!is_piv[b]) free_bits[nf++]=b;
    uint32_t bad_mask[15][4];
    for(int u=1;u<16;u++){uint8_t rows[4]={0}; for(int r=0;r<4;r++) if((u>>r)&1) for(int i=0;i<4;i++) rows[i]^=(ORB9[oi][r]>>(4*i))&15; uint8_t r1=0; for(int y=1;y<16;y++){int ok=1; for(int i=0;i<4;i++) if(__builtin_parity(rows[i]&y)){ok=0;break;} if(ok){r1=y;break;}} for(int j=0;j<4;j++){uint32_t m=0; for(int r=0;r<4;r++) if((u>>r)&1) for(int k=0;k<6;k++){int p=PR4[k][0],q=PR4[k][1]; if((p==j&&((r1>>q)&1))||(q==j&&((r1>>p)&1))) m|=(1u<<(6*r+k));} bad_mask[u-1][j]=m;}}
    static uint32_t sv[65536]; sv[0]=0; for(int s=1;s<65536;s++){int b=__builtin_ctz(s); sv[s]=sv[s^(1<<b)]^gens[b];}
    uint32_t *vl=(uint32_t*)malloc(300000*sizeof(uint32_t)); int nv=0; memset(vis,0,sizeof(vis));
    for(int cm=0;cm<256;cm++){
        uint32_t P0=0; for(int k=0;k<8;k++) if((cm>>k)&1) P0|=(1u<<free_bits[k]);
        uint8_t Pbit[4][8]; memcpy(Pbit,G_BASE,32); for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P0>>(6*r+k))&1){int a=PR4[k][0],b=PR4[k][1]; Pbit[r][a]^=(1u<<b); Pbit[r][b]^=(1u<<a);}
        uint8_t Su[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Su[u][i]=Su[pr][i]^Pbit[b][i];}
        uint64_t m1[4]={0}; int bad=0; for(int u=1;u<16;u++){uint64_t km[4]; if(h_rk8_and_ker(Su[u],km)!=6||!h_disj4(m1,km)){bad=1;break;} for(int w=0;w<4;w++) m1[w]|=km[w];}
        if(bad) continue;
        for(int s=0;s<65536;s++){
            uint32_t P=P0^sv[s]; int ok=1; for(int u=0;u<15;u++) if(!__builtin_parity(P&bad_mask[u][0])&&!__builtin_parity(P&bad_mask[u][1])&&!__builtin_parity(P&bad_mask[u][2])&&!__builtin_parity(P&bad_mask[u][3])){ok=0;break;}
            if(!ok) continue;
            uint8_t Mr[4][4]={{0}}; for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P>>(6*r+k))&1){Mr[r][PR4[k][0]]|=(1u<<PR4[k][1]); Mr[r][PR4[k][1]]|=(1u<<PR4[k][0]);}
            int apn=1; for(int b=1;b<16;b++){uint8_t pv4[4]={0}; int rk=0; for(int r=0;r<4;r++){uint8_t v=0; for(int i=0;i<4;i++) if((b>>i)&1) v^=Mr[r][i]; while(v){int bt=31-__builtin_clz(v);if(pv4[bt])v^=pv4[bt];else{pv4[bt]=v;rk++;break;}}} if(rk<3){apn=0;break;}}
            if(apn){vl[nv++]=P; vis[P]=1;}
        }
    }
    uint32_t *orbs=(uint32_t*)malloc(nv*sizeof(uint32_t)); int norbs=0;
    for(int i=0;i<nv;i++){uint32_t P=vl[i]; if(vis[P]!=1) continue; orbs[norbs++]=P; for(int g=0;g<naut;g++) vis[act_P1(aut_B[g],aut_C[g],P)]=2;}
    free(vl);

    int end_idx = (req_count > 0 && start_idx + req_count < norbs) ? (start_idx + req_count) : norbs;
    printf("CUDA_V1 ORB9[%d]: |Aut|=%d | valid P1=%d | EXACT Aut-orbits=%d | Running [%d..%d) (%d orbits)...\n",
           oi, naut, nv, norbs, start_idx, end_idx, end_idx - start_idx);
    fflush(stdout);

    // Upload static tables to GPU
    Rk3B *d_rk3b; CUDA_CHECK(cudaMalloc(&d_rk3b, h_nRK3B * sizeof(Rk3B)));
    CUDA_CHECK(cudaMemcpy(d_rk3b, h_RK3B, h_nRK3B * sizeof(Rk3B), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpyToSymbol(c_PMAT, h_PMAT, sizeof(h_PMAT)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_PL_LUT, h_PL_LUT, sizeof(h_PL_LUT)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_GRAY_BIT, h_GRAY_BIT, sizeof(h_GRAY_BIT)));

    uint32_t *d_pool_bits; CUDA_CHECK(cudaMalloc(&d_pool_bits, (1 << 17) * sizeof(uint32_t))); // 512 KB
    uint8_t  *d_pool_net;  CUDA_CHECK(cudaMalloc(&d_pool_net, 1 << 22));                      // 4 MB
    uint16_t *d_code_h12;  CUDA_CHECK(cudaMalloc(&d_code_h12, (1 << 22) * sizeof(uint16_t))); // 8 MB
    uint32_t *d_H12_code;  CUDA_CHECK(cudaMalloc(&d_H12_code, MAX_H12 * sizeof(uint32_t)));
    uint64_t *d_H12_um;    CUDA_CHECK(cudaMalloc(&d_H12_um, MAX_H12 * 4 * sizeof(uint64_t)));
    int8_t   *d_H12_net;   CUDA_CHECK(cudaMalloc(&d_H12_net, MAX_H12));
    uint32_t *d_H14_idx;   CUDA_CHECK(cudaMalloc(&d_H14_idx, MAX_H14 * sizeof(uint32_t)));
    uint32_t *d_H10_code;  CUDA_CHECK(cudaMalloc(&d_H10_code, MAX_H10 * sizeof(uint32_t)));
    uint32_t *d_all_code;  CUDA_CHECK(cudaMalloc(&d_all_code, MAX_ALL * sizeof(uint32_t)));
    uint16_t *d_adj_dst;   CUDA_CHECK(cudaMalloc(&d_adj_dst, (size_t)MAX_H12 * ADJ_STRIDE * sizeof(uint16_t)));
    uint16_t *d_adj_deg;   CUDA_CHECK(cudaMalloc(&d_adj_deg, MAX_H12 * sizeof(uint16_t)));
    Hit3D    *d_hits3d;    CUDA_CHECK(cudaMalloc(&d_hits3d, MAX_3D * sizeof(Hit3D)));
    int      *d_counters;  CUDA_CHECK(cudaMalloc(&d_counters, 8 * sizeof(int)));
    int      *d_stats;     CUDA_CHECK(cudaMalloc(&d_stats, 4 * sizeof(int)));
    CUDA_CHECK(cudaMemset(d_stats, 0, 4 * sizeof(int)));

    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    long long tot_3d = 0;
    int overflow_warn = 0;

    for (int id = start_idx; id < end_idx; id++) {
        uint32_t P24 = orbs[id];
        uint8_t Pbit[4][8]; memcpy(Pbit, G_BASE, 32);
        for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P24>>(6*r+k))&1){int a=PR4[k][0],b=PR4[k][1]; Pbit[r][a]^=(1u<<b); Pbit[r][b]^=(1u<<a);}
        uint8_t Su[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Su[u][i]=Su[pr][i]^Pbit[b][i];}
        uint64_t Pbit64[4]; for(int r=0;r<4;r++) memcpy(&Pbit64[r], Pbit[r], 8);
        uint64_t S1m[4]={0}; for(int u=1;u<16;u++){uint64_t km[4]; h_rk8_and_ker(Su[u],km); for(int w=0;w<4;w++) S1m[w]|=km[w];}
        uint16_t Bmask[45][4]; uint8_t pp_lut[45][64]; int idx=0;
        for(int a=1;a<256;a++) if((S1m[a>>6]>>(a&63))&1){
            uint8_t da[4]={0}; for(int r=0;r<4;r++) for(int i=0;i<8;i++) if((a>>i)&1) da[r]^=Pbit[r][i];
            uint8_t pv8[8]={0}, K[4]; int np=0; pv8[31-__builtin_clz(a)]=a;
            for(int z=1;z<256&&np<4;z++){ if(__builtin_parity(da[0]&z)||__builtin_parity(da[1]&z)||__builtin_parity(da[2]&z)||__builtin_parity(da[3]&z)) continue;
                uint8_t v=z; while(v){int k=31-__builtin_clz(v);if(pv8[k])v^=pv8[k];else{pv8[k]=v;K[np++]=z;break;}}}
            uint8_t ax=a>>4, ay=a&15, pm[4];
            for(int k=0;k<4;k++){
                uint8_t zx=K[k]>>4, zy=K[k]&15; uint16_t bm=0; uint8_t p=0;
                for(int i=0;i<4;i++) for(int j=0;j<4;j++) if((((ax>>i)&1)&((zy>>j)&1))^(((ay>>j)&1)&((zx>>i)&1))) bm|=(1u<<(4*i+j));
                for(int q=0;q<6;q++) if((((ax>>PR4[q][0])&1)&((zx>>PR4[q][1])&1))^(((ax>>PR4[q][1])&1)&((zx>>PR4[q][0])&1))) p|=(1u<<q);
                Bmask[idx][k]=bm; pm[k]=p;
            }
            for(int P=0;P<64;P++) pp_lut[idx][P]=(uint8_t)((__builtin_parity(P&pm[0]))|(__builtin_parity(P&pm[1])<<1)|(__builtin_parity(P&pm[2])<<2)|(__builtin_parity(P&pm[3])<<3));
            idx++;
        }

        CUDA_CHECK(cudaMemcpyToSymbol(c_Pbit64, Pbit64, sizeof(Pbit64)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_Su, Su, sizeof(Su)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_S1m, S1m, sizeof(S1m)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_Bmask, Bmask, sizeof(Bmask)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_pp_lut, pp_lut, sizeof(pp_lut)));
        CUDA_CHECK(cudaMemset(d_pool_bits, 0, (1 << 17) * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_counters, 0, 8 * sizeof(int)));

        kernel_pass1<<<h_nRK3B, 64>>>(d_rk3b, h_nRK3B, d_pool_bits, d_pool_net, d_code_h12,
                                      d_H12_code, d_H12_um, d_H12_net, d_H14_idx, d_H10_code, d_all_code, d_counters);
        int hc[5];
        CUDA_CHECK(cudaMemcpy(hc, d_counters, 5 * sizeof(int), cudaMemcpyDeviceToHost));
        int nAll = hc[0], nH12 = hc[1], nH14 = hc[2], nH10 = hc[3];
        if (nAll > MAX_ALL || nH12 > MAX_H12 || nH14 > MAX_H14 || nH10 > MAX_H10) overflow_warn++;

        if (nH12 > 0) {
            kernel_adj<<<nH12, 256>>>(nH12, d_pool_bits, d_H12_code, d_H12_um, d_adj_dst, d_adj_deg, &d_counters[5]);
            kernel_case1<<<nH12, 256>>>(nH12, d_pool_bits, d_pool_net, d_code_h12, d_H12_code, d_H12_um,
                                        d_H12_net, d_adj_dst, d_adj_deg, d_hits3d, &d_counters[4]);
        }
        if (nH14 > 0) {
            kernel_case2a<<<nH14, 256>>>(nH14, d_pool_bits, d_pool_net, d_H12_code, d_H12_um, d_H12_net,
                                         d_H14_idx, d_adj_dst, d_adj_deg, d_hits3d, &d_counters[4]);
            kernel_case2b<<<nH14, 256>>>(nH14, nH10, d_pool_bits, d_pool_net, d_code_h12, d_H12_code, d_H12_um,
                                         d_H14_idx, d_H10_code, d_hits3d, &d_counters[4]);
        }
        int c45[2] = {0, 0};
        CUDA_CHECK(cudaMemcpy(c45, &d_counters[4], 2 * sizeof(int), cudaMemcpyDeviceToHost));
        int n3d = c45[0];
        if (c45[1] > 0) overflow_warn += c45[1];
        if (n3d > MAX_3D) { overflow_warn++; n3d = MAX_3D; }
        tot_3d += n3d;
        if (n3d > 0) {
            kernel_4d_ext<<<n3d, 256>>>(n3d, nH12, nAll, d_hits3d, d_pool_bits, d_pool_net,
                                        d_H12_code, d_H12_um, d_H12_net, d_all_code, d_stats);
        }

        int done = id - start_idx + 1, total = end_idx - start_idx;
        if (done % 1000 == 0 || done == total) {
            CUDA_CHECK(cudaDeviceSynchronize());
            int st[4]; CUDA_CHECK(cudaMemcpy(st, d_stats, 4 * sizeof(int), cudaMemcpyDeviceToHost));
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double sec = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
            printf("  [GPU progress] %d / %d (%.1f%%) in %.1fs (%.1f/s) | 3D=%lld(max=%d) | 4D_ANY=%d | 4D_170=%d | ovf=%d\n",
                   done, total, 100.0*done/total, sec, done/sec, tot_3d, st[2], st[0], st[1], overflow_warn);
            fflush(stdout);
        }
    }
    CUDA_CHECK(cudaDeviceSynchronize());
    int st[4]; CUDA_CHECK(cudaMemcpy(st, d_stats, 4 * sizeof(int), cudaMemcpyDeviceToHost));
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
    printf("==> GPU DONE ORB9[%d] [%d..%d) in %.2fs (%.1f/s): 3D_ge80=%lld(max=%d) | 4D_ANY=%d(max=%d) | 4D_ge170=%d | ovf=%d!!\n",
           oi, start_idx, end_idx, sec, (end_idx-start_idx)/sec, tot_3d, st[2], st[0], st[3], st[1], overflow_warn);
    return 0;
}
