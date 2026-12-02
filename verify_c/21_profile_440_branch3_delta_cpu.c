#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

/*
 * COMPLEMENTARY-FLAT (4, 4, 0) BRANCH 3 (Alt_3, Alt_3) — 10-CORE APPLE M5 TURBO V3 (100% ZERO-GAP!)
 *   Exact C/pthread port of 09_profile_440_branch3_cuda.cu:
 *     - Unified 36-bucket Pass 1 (1 zero + 35 rank-2 alternating 4x4 forms, ONCE per F_1!).
 *     - Hoisted Case A (ONCE per F_1 across all 35 rank-2 gC buckets, deferred compute_um!).
 *     - Case B (for each r_0 in 1..15):
 *       * Undirected half-matrix Adj (lC2 > lC1 -> 2x faster) + adj12 triangle list!
 *       * Case B1 & B2a precomputed nsum[k] = net(ck)+net(ck^c1) with exact < 52 pruning!
 *       * Case B2b exact 1-bucket (n3==12) / 2-bucket (n3==14) H10 pigeonhole!
 *       * Full C0_all (net <= 12) 4D extension!
 *   Compile: clang -O3 -march=native -lpthread 08_profile_440_branch3_cpu.c -o 08_profile_440_branch3_cpu
 *   Run:     ./08_profile_440_branch3_cpu <ci 0..3> <nthreads=10> [start=0] [count=0(all)] [only_r0=0]
 */

#include "21_branch3_w1.h"

#define NUM_C      36
#define MAX_H12_C  20480
#define MAX_H14_C  2048
#define MAX_H10_C  96000
#define MAX_C0_ALL 400000
#define MAX_RH12   110000
#define MAX_RH14   8192
#define MAX_RH10   550000

static const uint16_t ORB_M4[4][4] = {
    {4105, 18, 8352, 19456}, {4105, 18, 8612, 19456},
    {4105, 18, 8928, 19456}, {18, 12717, 4681, 19456}
};
static const int PR4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static const uint8_t GRAY_BIT[15] = {0,1,0,2,0,1,0,3,0,1,0,2,0,1,0};

static uint8_t PMAT[64][4], C36_code[36], CMAT36[36][4];
static int8_t  gC_xor[36][36];
static uint8_t r0_maps[16][8];
static uint8_t Cy36[NUM_C][16];
static uint8_t Rad3_36[NUM_C][3];
static uint8_t B_rk3[65536];
static uint16_t *G_R0_MASK = NULL; /* per-orbit stabilizer-reduced admissible r0 mask (delta mode) */

static inline uint8_t mv4(uint16_t M, uint8_t v) {
    uint8_t r=0; for(int i=0;i<4;i++) if(__builtin_parity(((M>>(4*i))&15)&v)) r|=(1u<<i); return r;
}
static inline int disj4(const uint64_t a[4], const uint64_t b[4]) {
    return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3])) == 0ULL;
}
static inline int rk8_fast64(uint64_t m64) {
    uint8_t pv[8]={0}; int r=0;
    for(int i=0;i<8;i++){uint8_t x=(uint8_t)((m64>>(8*i))&0xff); while(x){int b=31-__builtin_clz(x);if(pv[b])x^=pv[b];else{pv[b]=x;r++;break;}}}
    return r;
}
static inline int rk8_and_ker(const uint8_t M[8], uint64_t kmask[4]) {
    uint8_t a[8]={M[0],M[1],M[2],M[3],M[4],M[5],M[6],M[7]}; int pcol[8],is_p[8]={0},r=0;
    for(int col=0;col<8;col++){uint8_t bit=1u<<col; int p=-1; for(int i=r;i<8;i++) if(a[i]&bit){p=i;break;} if(p<0)continue; uint8_t t=a[r];a[r]=a[p];a[p]=t; uint8_t ar=a[r]; for(int i=0;i<8;i++) if(i!=r&&(a[i]&bit)) a[i]^=ar; pcol[r]=col; is_p[col]=1; r++;}
    if(r==8) return 8;
    uint8_t nb[8]; int nf=0; for(int c=0;c<8;c++) if(!is_p[c]){uint8_t v=1u<<c; for(int i=0;i<r;i++) if((a[i]>>c)&1) v|=(1u<<pcol[i]); nb[nf++]=v;}
    kmask[0]=kmask[1]=kmask[2]=kmask[3]=0; for(int m=1;m<(1<<nf);m++){uint8_t v=0; for(int k=0;k<nf;k++) if((m>>k)&1) v^=nb[k]; kmask[v>>6]|=(1ULL<<(v&63));}
    return r;
}
static inline void compute_um_g(const uint8_t Su[16][8], int gC, uint32_t bp22, uint64_t um[4]) {
    uint32_t B=(bp22>>6)&65535u, P=bp22&63u;
    uint8_t Mf[8]={0};
    for(int i=0;i<4;i++){uint8_t rw=(B>>(4*i))&15; Mf[4+i]=(uint8_t)((PMAT[P][i]<<4)|rw); for(int j=0;j<4;j++) if((rw>>j)&1) Mf[j]|=(1u<<(4+i)); Mf[i]|=CMAT36[gC][i];}
    um[0]=um[1]=um[2]=um[3]=0;
    for(int u=0;u<16;u++){uint8_t M[8]; for(int i=0;i<8;i++) M[i]=Su[u][i]^Mf[i]; uint64_t km[4]; if(rk8_and_ker(M,km)<8) for(int w=0;w<4;w++) um[w]|=km[w];}
}

typedef struct {
    uint64_t *pool_bits;   // 36 * (1<<16) uint64 = 18 MB
    uint8_t  *pool_net;    // 36 * (1<<22) uint8 = 144 MB
    uint32_t *H12_bp;      // 36 * MAX_H12_C
    uint64_t *H12_um;      // 36 * MAX_H12_C * 4
    int8_t   *H12_net;     // 36 * MAX_H12_C
    uint32_t *H14_idx;     // 36 * MAX_H14_C
    uint32_t *H10_bp;      // 36 * MAX_H10_C
    uint32_t *C0_all;      // MAX_C0_ALL
    uint32_t *rH12_code;   // MAX_RH12
    uint64_t *rH12_um;     // MAX_RH12 * 4
    int8_t   *rH12_net;    // MAX_RH12
    uint32_t *code_rh12;   // 8 * (1<<22) uint32 = 128 MB
    uint32_t *rH14_idx;    // MAX_RH14
    uint32_t *rH10_code;   // MAX_RH10
    uint32_t *adj_cnt, *adj_off, *adj_cur, *adj_dst;
    uint32_t *adj12_cnt, *adj12_off, *adj12_cur, *adj12_dst;
    uint32_t *e_u, *e_v, *e12_u, *e12_v;
    uint8_t  *cp_lut;      // 45 * 36 * 64
    uint32_t *p24_buf, *p20_buf;
    int8_t   *nsum_buf;
    long long c_3dB, c_3dA, c_4dB_any, c_4dA_any, c_4dB_170, c_4dA_170;
    int max_3dB, max_3dA;
} WS;

static WS *alloc_ws(void) {
    WS *w = (WS*)calloc(1, sizeof(WS));
    w->pool_bits = (uint64_t*)malloc((size_t)NUM_C * (1 << 16) * sizeof(uint64_t));
    w->pool_net  = (uint8_t*) malloc((size_t)NUM_C * (1 << 22));
    w->H12_bp    = (uint32_t*)malloc((size_t)NUM_C * MAX_H12_C * sizeof(uint32_t));
    w->H12_um    = (uint64_t*)malloc((size_t)NUM_C * MAX_H12_C * 4 * sizeof(uint64_t));
    w->H12_net   = (int8_t*)  malloc((size_t)NUM_C * MAX_H12_C);
    w->H14_idx   = (uint32_t*)malloc((size_t)NUM_C * MAX_H14_C * sizeof(uint32_t));
    w->H10_bp    = (uint32_t*)malloc((size_t)NUM_C * MAX_H10_C * sizeof(uint32_t));
    w->C0_all    = (uint32_t*)malloc(MAX_C0_ALL * sizeof(uint32_t));
    w->rH12_code = (uint32_t*)malloc(MAX_RH12 * sizeof(uint32_t));
    w->rH12_um   = (uint64_t*)malloc(MAX_RH12 * 4 * sizeof(uint64_t));
    w->rH12_net  = (int8_t*)  malloc(MAX_RH12);
    w->code_rh12 = (uint32_t*)malloc((size_t)8 * (1 << 22) * sizeof(uint32_t));
    w->rH14_idx  = (uint32_t*)malloc(MAX_RH14 * sizeof(uint32_t));
    w->rH10_code = (uint32_t*)malloc(MAX_RH10 * sizeof(uint32_t));
    w->adj_cnt   = (uint32_t*)malloc(MAX_RH12 * sizeof(uint32_t));
    w->adj_off   = (uint32_t*)malloc((MAX_RH12 + 1) * sizeof(uint32_t));
    w->adj_cur   = (uint32_t*)malloc(MAX_RH12 * sizeof(uint32_t));
    w->adj_dst   = (uint32_t*)malloc(120000000ULL * sizeof(uint32_t));
    w->e_u       = (uint32_t*)malloc(60000000ULL * sizeof(uint32_t));
    w->e_v       = (uint32_t*)malloc(60000000ULL * sizeof(uint32_t));
    w->adj12_cnt = (uint32_t*)malloc(MAX_RH12 * sizeof(uint32_t));
    w->adj12_off = (uint32_t*)malloc((MAX_RH12 + 1) * sizeof(uint32_t));
    w->adj12_cur = (uint32_t*)malloc(MAX_RH12 * sizeof(uint32_t));
    w->adj12_dst = (uint32_t*)malloc(8000000ULL * sizeof(uint32_t));
    w->e12_u     = (uint32_t*)malloc(8000000ULL * sizeof(uint32_t));
    w->e12_v     = (uint32_t*)malloc(8000000ULL * sizeof(uint32_t));
    w->cp_lut    = (uint8_t*) malloc(256 * NUM_C * 64);
    w->p24_buf   = (uint32_t*)malloc(4096 * sizeof(uint32_t));
    w->p20_buf   = (uint32_t*)malloc(65536 * sizeof(uint32_t));
    w->nsum_buf  = (int8_t*)  malloc(4096);
    return w;
}

static inline int in_pool_g(const WS *w, int gC, uint32_t bp22) {
    return (int)((w->pool_bits[((size_t)gC << 16) + (bp22 >> 6)] >> (bp22 & 63)) & 1ULL);
}
static inline int net_g(const WS *w, int gC, uint32_t bp22) {
    return (int)w->pool_net[((size_t)gC << 22) | bp22] - 64;
}
static inline int in_pool_l(const WS *w, const uint8_t map[8], uint32_t lcode) {
    return in_pool_g(w, map[lcode >> 22], lcode & 0x3fffffu);
}
static inline int net_l(const WS *w, const uint8_t map[8], uint32_t lcode) {
    return net_g(w, map[lcode >> 22], lcode & 0x3fffffu);
}

static uint8_t  G_BASE[4][8];
static uint32_t *G_ORBS;
static int      G_START, G_END, G_R0_LO, G_R0_HI;
static atomic_int G_NEXT;
static int G_A4W1, G_A4W2, G_DELTA;
static uint16_t C_radicals[NUM_C];
 static atomic_llong G_R4POOL; static atomic_llong G_DONE, G_3DB, G_3DA, G_4DB_ANY, G_4DA_ANY, G_4DB_170, G_4DA_170;
static atomic_int G_MAX3DB, G_MAX3DA;
static struct timespec G_T0;

static void check_4d_caseB(WS *ws, const uint8_t Su[16][8], const uint8_t map[8],
                           const uint32_t H7[7], int s7, const uint64_t U[4], int nC0_all, int thr_s15) {
    for (int k = 0; k < nC0_all; k++) {
        uint32_t f0 = ws->C0_all[k];
        int s0 = net_g(ws, 0, f0);
        if (s0 > 12) continue;
        uint32_t g0 = H7[0] ^ f0; if (!in_pool_l(ws, map, g0)) continue;
        uint32_t g1 = H7[1] ^ f0; if (!in_pool_l(ws, map, g1)) continue;
        uint32_t g2 = H7[2] ^ f0; if (!in_pool_l(ws, map, g2)) continue;
        uint32_t g3 = H7[3] ^ f0; if (!in_pool_l(ws, map, g3)) continue;
        uint32_t g4 = H7[4] ^ f0; if (!in_pool_l(ws, map, g4)) continue;
        uint32_t g5 = H7[5] ^ f0; if (!in_pool_l(ws, map, g5)) continue;
        uint32_t g6 = H7[6] ^ f0; if (!in_pool_l(ws, map, g6)) continue;
        int s15 = s7 + s0 + net_l(ws,map,g0) + net_l(ws,map,g1) + net_l(ws,map,g2)
                + net_l(ws,map,g3) + net_l(ws,map,g4) + net_l(ws,map,g5) + net_l(ws,map,g6);
        uint64_t U2[4] = {U[0],U[1],U[2],U[3]}, ux[4];
        uint32_t ext[8] = {f0, g0, g1, g2, g3, g4, g5, g6};
        int ok = 1;
        for (int e = 0; e < 8; e++) {
            compute_um_g(Su, map[ext[e] >> 22], ext[e] & 0x3fffffu, ux);
            if (!disj4(U2, ux)) { ok = 0; break; }
            for(int w=0;w<4;w++) U2[w]|=ux[w];
        }
        if (ok) { ws->c_4dB_any++; if (s15 >= thr_s15) ws->c_4dB_170++; }
    }
}

static int slice_class;
static uint16_t slice_survivors(uint32_t, int, uint16_t);

static void solve_orbit(WS *ws, uint32_t P24, uint16_t orbit_r0_mask) {
    uint16_t allowed_r0 = G_DELTA ? slice_survivors(P24, slice_class, orbit_r0_mask) : 0;
    if (G_DELTA && !allowed_r0) return;

    uint8_t Pbit[4][8]; memcpy(Pbit, G_BASE, 32);
    for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P24>>(6*r+k))&1){int a=PR4[k][0],b=PR4[k][1]; Pbit[r][a]^=(1u<<b); Pbit[r][b]^=(1u<<a);}
    uint8_t Su[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Su[u][i]=Su[pr][i]^Pbit[b][i];}
    uint64_t Pbit64[4]; for(int r=0;r<4;r++) memcpy(&Pbit64[r], Pbit[r], 8);
    uint64_t S1m[4]={0}; for(int u=1;u<16;u++){uint64_t km[4]; rk8_and_ker(Su[u],km); for(int w=0;w<4;w++) S1m[w]|=km[w];}

    int allow_rank4_w2 = G_A4W2;
    int n2_w1 = 0;
    for (int u = 1; u < 16; ++u) {
        uint64_t matrix; memcpy(&matrix, Su[u], 8);
        if (rk8_fast64(matrix) == 4) n2_w1++;
    }
    if (G_DELTA) allow_rank4_w2 = (n2_w1 > 0);
    /* R3: exact S15 = 170 + 4*n2(W1) thresholds (L2 + L3 + n3=0) */
    int thr_s15  = G_DELTA ? (170 + 4 * n2_w1) : 170;
    int thr_B    = G_DELTA ? (80 + 2 * n2_w1) : 80;
    int thr_A_pn = 68;
    if (G_DELTA && n2_w1 > 0) {
        int num = 566 + 12 * n2_w1;
        int tA = (num + 6) / 7;
        if (tA & 1) tA++;
        thr_A_pn = tA - 14;
    }

    /* R1: precompute forbidden B*y values for ker(B_{f+u}) cap U2 == {0} (L1) */
    uint16_t forbid_By[NUM_C][16];
    if (G_DELTA) {
        uint8_t Su_A2[16][16], Su_C[16][16];
        for (int u = 1; u < 16; u++) {
            for (int y = 1; y < 16; y++) {
                uint8_t a2 = 0, cc = 0;
                for (int i = 0; i < 4; i++) {
                    if (__builtin_parity((Su[u][i] & 15) & y)) a2 |= (1u << i);
                    if (__builtin_parity((Su[u][4+i] & 15) & y)) cc |= (1u << i);
                }
                Su_A2[u][y] = a2;
                Su_C[u][y] = cc;
            }
        }
        for (int gC = 0; gC < NUM_C; gC++) {
            for (int y = 1; y < 16; y++) {
                uint8_t cy = Cy36[gC][y];
                uint16_t mask = 0;
                for (int u = 1; u < 16; u++) {
                    if (Su_A2[u][y] == cy) mask |= (uint16_t)(1u << Su_C[u][y]);
                }
                forbid_By[gC][y] = mask;
            }
        }
    }

    uint16_t Bmask[256][4]; int idx=0;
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
            uint8_t cc=C36_code[gC];
            uint8_t cn=(uint8_t)((__builtin_parity(cc&cm[0]))|(__builtin_parity(cc&cm[1])<<1)|(__builtin_parity(cc&cm[2])<<2)|(__builtin_parity(cc&cm[3])<<3));
            for(int P=0;P<64;P++){
                uint8_t pn=(uint8_t)((__builtin_parity(P&pm[0]))|(__builtin_parity(P&pm[1])<<1)|(__builtin_parity(P&pm[2])<<2)|(__builtin_parity(P&pm[3])<<3));
                ws->cp_lut[idx*(NUM_C*64) + gC*64 + P] = cn ^ pn;
            }
        }
        idx++;
    }

    // PASS 1: 36 buckets ONCE per F_1!
    memset(ws->pool_bits, 0, (size_t)NUM_C * (1 << 16) * sizeof(uint64_t));
    int nH12_c[NUM_C]={0}, nH14_c[NUM_C]={0}, nH10_c[NUM_C]={0}, nC0_all=0;
    uint64_t live_gC = ~0ULL;
    if (G_DELTA) {
        live_gC = 1ULL; /* gC=0 always live */
        for (int gC = 1; gC < NUM_C; gC++) {
            if (allowed_r0 & C_radicals[gC]) live_gC |= (1ULL << gC);
        }
    }
    for (int B = 0; B < 65536; B++) {
        uint64_t gC_ok = live_gC;
        if (G_DELTA) {
            uint8_t bcol[4] = {0}, By[16];
            for (int i = 0; i < 4; i++) {
                uint8_t rw = (uint8_t)((B >> (4 * i)) & 15);
                for (int j = 0; j < 4; j++) if ((rw >> j) & 1) bcol[j] |= (1u << i);
            }
            By[0] = 0;
            for (int y = 1; y < 16; y++) { int b = __builtin_ctz(y); By[y] = By[y ^ (1 << b)] ^ bcol[b]; }
            gC_ok = 0ULL;
            for (int gC = 0; gC < NUM_C; gC++) {
                if (!((live_gC >> gC) & 1ULL)) continue;
                if (gC == 0) {
                    if (!B_rk3[B]) continue;
                } else {
                    int zc = (By[Rad3_36[gC][0]] == 0) + (By[Rad3_36[gC][1]] == 0) + (By[Rad3_36[gC][2]] == 0);
                    if (zc != 1) continue;
                }
                int ok_u2 = 1;
                for (int y = 1; y < 16; y++) {
                    if ((forbid_By[gC][y] >> By[y]) & 1u) { ok_u2 = 0; break; }
                }
                if (ok_u2) gC_ok |= (1ULL << gC);
            }
            if (!gC_ok) continue;
        }
        uint8_t bp[256];
        for(int a=0;a<idx;a++) bp[a]=(uint8_t)((__builtin_parity(B&Bmask[a][0]))|(__builtin_parity(B&Bmask[a][1])<<1)|(__builtin_parity(B&Bmask[a][2])<<2)|(__builtin_parity(B&Bmask[a][3])<<3));
        uint8_t mfb[8]={0};
        for(int i=0;i<4;i++){uint8_t rw=(B>>(4*i))&15; mfb[4+i]=rw; for(int j=0;j<4;j++) if((rw>>j)&1) mfb[j]|=(1u<<(4+i));}
        for (int gC = 0; gC < NUM_C; gC++) {
            if (!((gC_ok >> gC) & 1ULL)) continue;
            for (int P = 0; P < 64; P++) {
            int cp = (gC << 6) | P;
            int ok = 1;
            for (int a = 0; a < idx; a++) if (bp[a] == ws->cp_lut[a*(NUM_C*64)+cp]) { ok = 0; break; }
            if (!ok) continue;
            uint8_t Mf[8];
            for(int i=0;i<4;i++){ Mf[i]=mfb[i]|CMAT36[gC][i]; Mf[4+i]=(uint8_t)((PMAT[P][i]<<4)|mfb[4+i]); }
            uint64_t km[4]; int rkf = rk8_and_ker(Mf, km); if (!(rkf == 6 || (allow_rank4_w2 && rkf == 4))) continue;
            if (!disj4(S1m, km)) continue;
            uint64_t cur64; memcpy(&cur64, Mf, 8);
            int nb=0, r4=(rkf == 4), bad=0;
            for(int step=0;step<15;step++){cur64^=Pbit64[GRAY_BIT[step]]; int rku=rk8_fast64(cur64); if(rku==8)nb++; else if(rku==4)r4++; else if(rku<=2){bad=1;break;}}
            if (bad) continue;
            if (rkf == 4) atomic_fetch_add(&G_R4POOL, 1);
            int net = nb - 4 * r4;
            uint32_t bp22 = ((uint32_t)B << 6) | (uint32_t)P;
            ws->pool_bits[((size_t)gC << 16) + (bp22 >> 6)] |= (1ULL << (bp22 & 63));
            ws->pool_net[((size_t)gC << 22) | bp22] = (uint8_t)(net + 64);
            if (gC == 0) {
                if (nC0_all == MAX_C0_ALL) abort();
                ws->C0_all[nC0_all++] = bp22;
            }
            if (net >= 12) {
                if (nH12_c[gC] == MAX_H12_C) abort();
                int ih = nH12_c[gC]++;
                size_t pos = (size_t)gC * MAX_H12_C + ih;
                ws->H12_bp[pos] = bp22; ws->H12_net[pos] = (int8_t)net;
                compute_um_g(Su, gC, bp22, &ws->H12_um[4 * pos]);
                if (net == 14) {
                    if (nH14_c[gC] == MAX_H14_C) abort();
                    ws->H14_idx[(size_t)gC * MAX_H14_C + nH14_c[gC]++] = (uint32_t)ih;
                }
            } else if (net == 10 && gC > 0) {
                if (nH10_c[gC] == MAX_H10_C) abort();
                ws->H10_bp[(size_t)gC * MAX_H10_C + nH10_c[gC]++] = bp22;
            }
            }
        }
    }

    // HOISTED CASE A: ONCE per F_1 across all 35 rank-2 gC buckets!
    for (int a0 = 0; a0 < nH14_c[0]; a0++) {
        uint32_t i0 = ws->H14_idx[a0];
        uint32_t f0 = ws->H12_bp[i0];
        const uint64_t *u0 = &ws->H12_um[4 * i0];
        int np24 = 0, np20 = 0;
        for (int gC = 1; gC < NUM_C; gC++) {
            const uint64_t *pb = ws->pool_bits + ((size_t)gC << 16);
            const uint8_t  *pn = ws->pool_net  + ((size_t)gC << 22);
            size_t b12 = (size_t)gC * MAX_H12_C;
            for (int i = 0; i < nH12_c[gC]; i++) {
                uint32_t bp = ws->H12_bp[b12 + i], bpf = bp ^ f0;
                if (!((pb[bpf >> 6] >> (bpf & 63)) & 1ULL)) continue;
                int ng = ws->H12_net[b12 + i], ngf = (int)pn[bpf] - 64;
                if (ngf >= 12 && bpf < bp) continue;
                int ps = ng + ngf; if (ps < 20) continue;
                if (!disj4(u0, &ws->H12_um[4 * (b12 + i)])) continue;
                uint32_t canon = ((uint32_t)gC << 22) | ((bp < bpf) ? bp : bpf);
                if (np20 == 65536) abort();
                ws->p20_buf[np20++] = canon;
                if (ps >= 24) {
                    if (np24 == 4096) abort();
                    ws->p24_buf[np24++] = canon;
                }
            }
            size_t b10 = (size_t)gC * MAX_H10_C;
            for (int i = 0; i < nH10_c[gC]; i++) {
                uint32_t bp = ws->H10_bp[b10 + i], bpf = bp ^ f0;
                if (bpf < bp || !((pb[bpf >> 6] >> (bpf & 63)) & 1ULL)) continue;
                if ((int)pn[bpf] - 64 != 10) continue;
                if (np20 == 65536) abort();
                ws->p20_buf[np20++] = ((uint32_t)gC << 22) | bp;
            }
        }
        for (int i = 0; i < np24; i++) {
            uint32_t g1 = ws->p24_buf[i]; int gC1 = g1 >> 22; uint32_t bp1 = g1 & 0x3fffffu;
            int pn1 = net_g(ws, gC1, bp1) + net_g(ws, gC1, bp1 ^ f0);
            for (int j = 0; j < np20; j++) {
                uint32_t g2 = ws->p20_buf[j]; int gC2 = g2 >> 22;
                if (allowed_r0 && !(allowed_r0 & C_radicals[gC1] & C_radicals[gC2])) continue;
                int gC3 = gC_xor[gC1][gC2]; if (gC3 <= 0) continue;
                uint32_t bp2 = g2 & 0x3fffffu, bp3 = bp1 ^ bp2, bp3f = bp3 ^ f0;
                if (!in_pool_g(ws, gC3, bp3) || !in_pool_g(ws, gC3, bp3f)) continue;
                int pn2 = net_g(ws, gC2, bp2) + net_g(ws, gC2, bp2 ^ f0);
                int pn3 = net_g(ws, gC3, bp3) + net_g(ws, gC3, bp3f);
                if (pn1 + pn2 + pn3 < thr_A_pn) continue;
                uint64_t U[4] = {u0[0],u0[1],u0[2],u0[3]}, ux[4];
                int gcs[6] = {gC1, gC1, gC2, gC2, gC3, gC3};
                uint32_t bps[6] = {bp1, bp1^f0, bp2, bp2^f0, bp3, bp3f};
                int ok = 1;
                for (int e = 0; e < 6; e++) {
                    compute_um_g(Su, gcs[e], bps[e], ux);
                    if (!disj4(U, ux)) { ok = 0; break; }
                    for (int w = 0; w < 4; w++) U[w] |= ux[w];
                }
                if (!ok) continue;
                int s7 = 14 + pn1 + pn2 + pn3;
                ws->c_3dA++; if (s7 > ws->max_3dA) ws->max_3dA = s7;
                // 4D ext for Case A
                for (int gC4 = 1; gC4 < NUM_C; gC4++) {
                    if (gC4 == gC1 || gC4 == gC2 || gC4 == gC3) continue;
                    if (allowed_r0 && !(allowed_r0 & C_radicals[gC1] & C_radicals[gC2] & C_radicals[gC4])) continue;
                    int gC5 = gC_xor[gC4][gC1], gC6 = gC_xor[gC4][gC2], gC7 = gC_xor[gC4][gC3];
                    if (gC5 <= 0 || gC6 <= 0 || gC7 <= 0) continue;
                    int tot = nH12_c[gC4] + nH10_c[gC4];
                    size_t b12 = (size_t)gC4 * MAX_H12_C, b10 = (size_t)gC4 * MAX_H10_C;
                    for (int k = 0; k < tot; k++) {
                        uint32_t bp4 = (k < nH12_c[gC4]) ? ws->H12_bp[b12+k] : ws->H10_bp[b10+(k-nH12_c[gC4])];
                        int egC[8] = {gC4,gC4,gC5,gC5,gC6,gC6,gC7,gC7};
                        uint32_t ebp[8] = {bp4, bp4^f0, bp4^bp1, bp4^bp1^f0, bp4^bp2, bp4^bp2^f0, bp4^bp3, bp4^bp3^f0};
                        int ok4 = 1, s15 = s7 + net_g(ws, gC4, bp4);
                        for (int e = 1; e < 8; e++) { if (!in_pool_g(ws, egC[e], ebp[e])) { ok4=0; break; } s15 += net_g(ws, egC[e], ebp[e]); }
                        if (!ok4) continue;
                        uint64_t U2[4] = {U[0],U[1],U[2],U[3]};
                        for (int e = 0; e < 8; e++) { compute_um_g(Su, egC[e], ebp[e], ux); if (!disj4(U2, ux)) { ok4=0; break; } for(int w=0;w<4;w++) U2[w]|=ux[w]; }
                        if (ok4) { ws->c_4dA_any++; if (s15 >= thr_s15) ws->c_4dA_170++; }
                    }
                }
            }
        }
    }

    // CASE B across r0 = G_R0_LO .. G_R0_HI
    for (int r0 = G_R0_LO; r0 <= G_R0_HI; r0++) {
        if (allowed_r0 && !(allowed_r0 & (1u << r0))) continue;
        const uint8_t *map = r0_maps[r0];
        int off12[8], off10[8], s12 = 0, s14 = 0, s10 = 0;
        for (int lC = 1; lC <= 7; lC++) {
            int gC = map[lC];
            off12[lC - 1] = s12;
            size_t b12 = (size_t)gC * MAX_H12_C;
            for (int i = 0; i < nH12_c[gC]; i++) {
                uint32_t bp = ws->H12_bp[b12 + i], lcode = ((uint32_t)lC << 22) | bp;
                if (s12 == MAX_RH12) abort();
                ws->rH12_code[s12] = lcode; ws->rH12_net[s12] = ws->H12_net[b12 + i];
                memcpy(&ws->rH12_um[4 * s12], &ws->H12_um[4 * (b12 + i)], 32);
                ws->code_rh12[lcode] = (uint32_t)s12;
                if (ws->H12_net[b12 + i] == 14) {
                    if (s14 == MAX_RH14) abort();
                    ws->rH14_idx[s14++] = (uint32_t)s12;
                }
                s12++;
            }
            off10[lC - 1] = s10;
            size_t b10 = (size_t)gC * MAX_H10_C;
            if (s10 + nH10_c[gC] > MAX_RH10) abort();
            for (int i = 0; i < nH10_c[gC]; i++) ws->rH10_code[s10++] = ((uint32_t)lC << 22) | ws->H10_bp[b10 + i];
        }
        off12[7] = s12; off10[7] = s10;

        // Undirected half-matrix Adj (lC2 > lC1 -> 2x faster!) + adj12
        memset(ws->adj_cnt, 0, s12 * sizeof(uint32_t));
        memset(ws->adj12_cnt, 0, s12 * sizeof(uint32_t));
        uint32_t ne = 0, ne12 = 0;
        for (int lC1 = 1; lC1 <= 6; lC1++) {
            int i_lo = off12[lC1 - 1], i_hi = off12[lC1];
            for (int lC2 = lC1 + 1; lC2 <= 7; lC2++) {
                int gC3 = map[lC1 ^ lC2];
                const uint64_t *pb3 = ws->pool_bits + ((size_t)gC3 << 16);
                const uint8_t  *pn3 = ws->pool_net  + ((size_t)gC3 << 22);
                int j_lo = off12[lC2 - 1], j_hi = off12[lC2];
                int can_tri = (lC2 < (lC1 ^ lC2));
                for (int i = i_lo; i < i_hi; i++) {
                    uint32_t bp1 = ws->rH12_code[i] & 0x3fffffu;
                    const uint64_t *u1 = &ws->rH12_um[4 * i];
                    for (int j = j_lo; j < j_hi; j++) {
                        uint32_t bp3 = bp1 ^ (ws->rH12_code[j] & 0x3fffffu);
                        if (!((pb3[bp3 >> 6] >> (bp3 & 63)) & 1ULL)) continue;
                        if (!disj4(u1, &ws->rH12_um[4 * j])) continue;
                        if (ne == 60000000) abort();
                        ws->e_u[ne] = (uint32_t)i; ws->e_v[ne] = (uint32_t)j; ne++;
                        ws->adj_cnt[i]++; ws->adj_cnt[j]++;
                        if (can_tri && (int)pn3[bp3] - 64 >= 12) {
                            if (ne12 == 8000000) abort();
                            ws->e12_u[ne12] = (uint32_t)i; ws->e12_v[ne12] = (uint32_t)j; ne12++;
                            ws->adj12_cnt[i]++;
                        }
                    }
                }
            }
        }
        uint32_t pos = 0, pos12 = 0;
        for (int i = 0; i < s12; i++) {
            ws->adj_off[i] = pos; ws->adj_cur[i] = pos; pos += ws->adj_cnt[i];
            ws->adj12_off[i] = pos12; ws->adj12_cur[i] = pos12; pos12 += ws->adj12_cnt[i];
        }
        ws->adj_off[s12] = pos; ws->adj12_off[s12] = pos12;
        for (uint32_t e = 0; e < ne; e++) { uint32_t u=ws->e_u[e], v=ws->e_v[e]; ws->adj_dst[ws->adj_cur[u]++]=v; ws->adj_dst[ws->adj_cur[v]++]=u; }
        for (uint32_t e = 0; e < ne12; e++) { uint32_t u=ws->e12_u[e], v=ws->e12_v[e]; ws->adj12_dst[ws->adj12_cur[u]++]=v; }

        // CASE B1 (adj12 triangles + nsum < 52 pruning!)
        for (int i1 = 0; i1 < off12[6]; i1++) {
            uint32_t t_lo = ws->adj12_off[i1], t_hi = ws->adj12_off[i1 + 1];
            if (t_lo == t_hi) continue;
            uint32_t c1 = ws->rH12_code[i1], C1 = c1 >> 22; int n1 = ws->rH12_net[i1];
            const uint64_t *u1 = &ws->rH12_um[4 * i1];
            uint32_t s_off = ws->adj_off[i1], e_off = ws->adj_off[i1 + 1];
            int deg = (int)(e_off - s_off);
            if (deg > 4096) abort();
            for (int k = 0; k < deg; k++) {
                uint32_t j = ws->adj_dst[s_off + k];
                ws->nsum_buf[k] = (int8_t)(ws->rH12_net[j] + net_l(ws, map, ws->rH12_code[j] ^ c1));
            }
            for (uint32_t t = t_lo; t < t_hi; t++) {
                uint32_t i2 = ws->adj12_dst[t], c2 = ws->rH12_code[i2], c3 = c1 ^ c2;
                uint32_t i3 = ws->code_rh12[c3];
                uint64_t u123[4]; for(int w=0;w<4;w++) u123[w]=u1[w]|ws->rH12_um[4*i2+w];
                if (!disj4(u123, &ws->rH12_um[4*i3])) continue;
                for(int w=0;w<4;w++) u123[w]|=ws->rH12_um[4*i3+w];
                int s123 = n1 + ws->rH12_net[i2] + ws->rH12_net[i3];
                int need = (thr_B - 28) - s123;
                uint32_t C2 = c2 >> 22, C3 = c3 >> 22;
                for (int k = 0; k < deg; k++) {
                    int n45 = (int)ws->nsum_buf[k]; if (n45 < need) continue;
                    uint32_t i4 = ws->adj_dst[s_off + k], c4 = ws->rH12_code[i4], C4 = c4 >> 22;
                    if (C4 == C1 || C4 == C2 || C4 == C3) continue;
                    uint32_t c6 = c4 ^ c2; if (!in_pool_l(ws, map, c6)) continue;
                    uint32_t c7 = c4 ^ c3; if (!in_pool_l(ws, map, c7)) continue;
                    int s7 = s123 + n45 + net_l(ws,map,c6) + net_l(ws,map,c7);
                    if (s7 < thr_B) continue;
                    if (!disj4(u123, &ws->rH12_um[4*i4])) continue;
                    uint64_t U[4]; for(int w=0;w<4;w++) U[w]=u123[w]|ws->rH12_um[4*i4+w];
                    uint64_t ux[4]; uint32_t c5 = c4 ^ c1;
                    compute_um_g(Su, map[c5>>22], c5&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                    compute_um_g(Su, map[c6>>22], c6&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                    compute_um_g(Su, map[c7>>22], c7&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                    ws->c_3dB++; if(s7>ws->max_3dB) ws->max_3dB=s7;
                    uint32_t H7[7]={c1,c2,c3,c4,c5,c6,c7}; check_4d_caseB(ws,Su,map,H7,s7,U,nC0_all,thr_s15);
                }
            }
        }

        // CASE B2a (nsum < 52 pruning!)
        for (int a1 = 0; a1 < s14; a1++) {
            uint32_t i1 = ws->rH14_idx[a1], c1 = ws->rH12_code[i1];
            const uint64_t *u1 = &ws->rH12_um[4 * i1];
            uint32_t s_off = ws->adj_off[i1], e_off = ws->adj_off[i1 + 1];
            int deg = (int)(e_off - s_off);
            if (deg > 4096) abort();
            for (int k = 0; k < deg; k++) {
                uint32_t j = ws->adj_dst[s_off + k];
                ws->nsum_buf[k] = (int8_t)(ws->rH12_net[j] + net_l(ws, map, ws->rH12_code[j] ^ c1));
            }
            for (int p2 = 0; p2 < deg; p2++) {
                int s3 = 14 + (int)ws->nsum_buf[p2]; if (s3 < thr_B - 56) continue;
                int need = (thr_B - 28) - s3;
                uint32_t i2 = ws->adj_dst[s_off + p2], c2 = ws->rH12_code[i2], c12 = c1 ^ c2;
                uint32_t C2 = c2 >> 22, C12 = c12 >> 22;
                uint64_t u12p[4]; for(int w=0;w<4;w++) u12p[w]=u1[w]|ws->rH12_um[4*i2+w];
                for (int p3 = p2 + 1; p3 < deg; p3++) {
                    int n3 = (int)ws->nsum_buf[p3]; if (n3 < need) continue;
                    uint32_t i3 = ws->adj_dst[s_off + p3], c3 = ws->rH12_code[i3], C3 = c3 >> 22;
                    if (C3 == C2 || C3 == C12) continue;
                    uint32_t c23 = c2 ^ c3; if (!in_pool_l(ws, map, c23)) continue;
                    uint32_t c123 = c12 ^ c3; if (!in_pool_l(ws, map, c123)) continue;
                    int s7 = s3 + n3 + net_l(ws,map,c23) + net_l(ws,map,c123);
                    if (s7 < thr_B) continue;
                    if (!disj4(u12p, &ws->rH12_um[4*i3])) continue;
                    uint64_t U[4]; for(int w=0;w<4;w++) U[w]=u12p[w]|ws->rH12_um[4*i3+w];
                    uint64_t ux[4]; uint32_t c13 = c1 ^ c3;
                    compute_um_g(Su, map[c12>>22], c12&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                    compute_um_g(Su, map[c13>>22], c13&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                    compute_um_g(Su, map[c23>>22], c23&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                    compute_um_g(Su, map[c123>>22], c123&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                    ws->c_3dB++; if(s7>ws->max_3dB) ws->max_3dB=s7;
                    uint32_t H7[7]={c1,c2,c12,c3,c13,c23,c123}; check_4d_caseB(ws,Su,map,H7,s7,U,nC0_all,thr_s15);
                }
            }
        }

        // CASE B2b (1-bucket / 2-bucket H10 pigeonhole!)
        for (int a1 = 0; a1 < s14; a1++) {
            uint32_t i1 = ws->rH14_idx[a1], c1 = ws->rH12_code[i1], C1 = c1 >> 22;
            const uint64_t *u1 = &ws->rH12_um[4 * i1];
            for (int a2 = a1 + 1; a2 < s14; a2++) {
                uint32_t i2 = ws->rH14_idx[a2], c2 = ws->rH12_code[i2], C2 = c2 >> 22;
                if (C2 == C1) continue;
                uint32_t c3 = c1 ^ c2;
                if (!in_pool_l(ws, map, c3)) continue;
                int n3 = net_l(ws, map, c3); if (n3 < 12) continue;
                if (!disj4(u1, &ws->rH12_um[4*i2])) continue;
                uint32_t i3 = ws->code_rh12[c3], C3 = c3 >> 22;
                uint64_t u123[4]; for(int w=0;w<4;w++) u123[w]=u1[w]|ws->rH12_um[4*i2+w];
                if (!disj4(u123, &ws->rH12_um[4*i3])) continue;
                for(int w=0;w<4;w++) u123[w]|=ws->rH12_um[4*i3+w];
                int s123 = 28 + n3, nbuck = (n3 == 12) ? 1 : 2, picked = 0;
                for (int lC4 = 1; lC4 <= 7 && picked < nbuck; lC4++) {
                    if (lC4 == (int)C1 || lC4 == (int)C2 || lC4 == (int)C3) continue;
                    picked++;
                    for (int m = off10[lC4-1]; m < off10[lC4]; m++) {
                        uint32_t c4 = ws->rH10_code[m];
                        uint32_t c5 = c4 ^ c1; if (!in_pool_l(ws, map, c5)) continue;
                        uint32_t c6 = c4 ^ c2; if (!in_pool_l(ws, map, c6)) continue;
                        uint32_t c7 = c4 ^ c3; if (!in_pool_l(ws, map, c7)) continue;
                        int s7 = s123 + 10 + net_l(ws,map,c5) + net_l(ws,map,c6) + net_l(ws,map,c7);
                        if (s7 < thr_B) continue;
                        uint64_t U[4]={u123[0],u123[1],u123[2],u123[3]}, ux[4];
                        compute_um_g(Su, map[c4>>22], c4&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                        compute_um_g(Su, map[c5>>22], c5&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                        compute_um_g(Su, map[c6>>22], c6&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                        compute_um_g(Su, map[c7>>22], c7&0x3fffffu, ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                        ws->c_3dB++; if(s7>ws->max_3dB) ws->max_3dB=s7;
                        uint32_t H7[7]={c1,c2,c3,c4,c5,c6,c7}; check_4d_caseB(ws,Su,map,H7,s7,U,nC0_all,thr_s15);
                    }
                }
            }
        }
    }
}

static void *worker(void *arg) {
    (void)arg;
    WS *ws = alloc_ws();
    int total = G_END - G_START;
    while (1) {
        int id = atomic_fetch_add(&G_NEXT, 1);
        if (id >= G_END) break;
        ws->c_3dB = ws->c_3dA = ws->c_4dB_any = ws->c_4dA_any = ws->c_4dB_170 = ws->c_4dA_170 = 0;
        ws->max_3dB = ws->max_3dA = 0;
        solve_orbit(ws, G_ORBS[id], G_R0_MASK ? G_R0_MASK[id] : 0u);
        atomic_fetch_add(&G_3DB, ws->c_3dB); atomic_fetch_add(&G_3DA, ws->c_3dA);
        atomic_fetch_add(&G_4DB_ANY, ws->c_4dB_any); atomic_fetch_add(&G_4DA_ANY, ws->c_4dA_any);
        atomic_fetch_add(&G_4DB_170, ws->c_4dB_170); atomic_fetch_add(&G_4DA_170, ws->c_4dA_170);
        int prev = atomic_load(&G_MAX3DB); while (ws->max_3dB > prev && !atomic_compare_exchange_weak(&G_MAX3DB, &prev, ws->max_3dB)) {}
        prev = atomic_load(&G_MAX3DA); while (ws->max_3dA > prev && !atomic_compare_exchange_weak(&G_MAX3DA, &prev, ws->max_3dA)) {}
        long long done = atomic_fetch_add(&G_DONE, 1) + 1;
        if (done % 10 == 0 || done == total) {
            struct timespec t1; clock_gettime(CLOCK_MONOTONIC, &t1);
            double sec = (t1.tv_sec - G_T0.tv_sec) + 1e-9*(t1.tv_nsec - G_T0.tv_nsec);
            printf("  [M5_V3] %lld / %d (%.1f%%) in %.1fs (%.2f orb/s) | 3D_B=%lld(max=%d) 3D_A=%lld(max=%d) | 4D_ANY=%lld+%lld | 4D_170=%lld+%lld\n",
                   done, total, 100.0*done/total, sec, done/sec,
                   (long long)atomic_load(&G_3DB), (int)atomic_load(&G_MAX3DB),
                   (long long)atomic_load(&G_3DA), (int)atomic_load(&G_MAX3DA),
                   (long long)atomic_load(&G_4DB_ANY), (long long)atomic_load(&G_4DA_ANY),
                   (long long)atomic_load(&G_4DB_170), (long long)atomic_load(&G_4DA_170));
            fflush(stdout);
        }
    }
    return NULL;
}

static inline uint8_t eval_Q1(uint8_t x) { return (uint8_t)((((x>>1)&1)&((x>>2)&1)) | ((((x&1)&((x>>2)&1))<<1)) | ((((x&1)&((x>>1)&1))<<2))); }
static inline uint8_t eval_B1_alt3(const uint16_t M[4], uint8_t x, uint8_t y) {
    uint8_t out=0; for(int r=0;r<4;r++){int val=0; for(int j=0;j<4;j++) if((y>>j)&1) val^=__builtin_parity(((M[j]>>(4*r))&15)&x); if(val) out|=(1u<<r);} return out;
}
static uint16_t slice_aut_a[4096];
static int find_aut_alt3(int ci, uint16_t aut_B[64], uint16_t aut_C[64]) {
    uint16_t GL3[168]; int nGL3 = 0;
    for (int m=0;m<512;m++){uint8_t pv[3]={0}; int r=0; for(int i=0;i<3;i++){uint8_t v=(m>>(3*i))&7; while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;r++;break;}}} if(r==3) GL3[nGL3++]=(uint16_t)m;}
    static uint16_t AC_A[12000], AC_C[12000]; int nAC = 0;
    for (int g = 0; g < nGL3; g++) {
        uint16_t A3 = GL3[g]; uint8_t c3row[3]={0}; for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(((A3>>(3*i))>>j)&1) c3row[j]|=(1u<<i);
        for (int a3 = 0; a3 < 8; a3++) for (int c3 = 0; c3 < 8; c3++) {
            uint16_t A = (uint16_t)(((A3)&7) | (((A3>>3)&7)<<4) | (((A3>>6)&7)<<8) | ((a3 | 8)<<12));
            uint16_t C = (uint16_t)((c3row[0]|(((c3>>0)&1)<<3)) | ((c3row[1]|(((c3>>1)&1)<<3))<<4) | ((c3row[2]|(((c3>>2)&1)<<3))<<8) | (8<<12));
            int ok = 1;
            for (int k=0;k<6 && ok;k++){int ep=1<<PR4[k][0], eq=1<<PR4[k][1]; uint8_t lhs = mv4(C, eval_Q1(mv4(A, ep^eq)) ^ eval_Q1(mv4(A, ep)) ^ eval_Q1(mv4(A, eq)) ^ eval_Q1(0)); uint8_t rhs = eval_Q1(ep^eq) ^ eval_Q1(ep) ^ eval_Q1(eq) ^ eval_Q1(0); if (lhs != rhs) ok = 0;}
            if (ok) { AC_A[nAC] = A; AC_C[nAC] = C; nAC++; }
        }
    }
    int naut = 0; uint16_t target[4];
    for (int j=0;j<4;j++){ uint16_t t=0; for(int i=0;i<4;i++) t |= (uint16_t)(eval_B1_alt3(ORB_M4[ci], 1u<<i, 1u<<j) << (4*i)); target[j]=t; }
    for (int ac = 0; ac < nAC; ac++) {
        uint16_t A = AC_A[ac], C = AC_C[ac], cand[4];
        for (int y=0;y<4;y++){ uint16_t t=0; for(int i=0;i<4;i++) t |= (uint16_t)(mv4(C, eval_B1_alt3(ORB_M4[ci], mv4(A, 1u<<i), 1u<<y)) << (4*i)); cand[y]=t; }
        uint16_t Bcol[4]; int ok = 1;
        for (int j=0;j<4 && ok;j++){ int found = 0; for (int y=1;y<16;y++){ uint16_t t=0; for(int b=0;b<4;b++) if((y>>b)&1) t ^= cand[b]; if (t == target[j]) { Bcol[j] = y; found = 1; break; } } if (!found) ok = 0; }
        if (!ok) continue;
        uint16_t B = 0; for(int r=0;r<4;r++) for(int c=0;c<4;c++) if((Bcol[c]>>r)&1) B |= (1u<<(4*r+c));
        uint8_t pv[4]={0}; int rk=0; for(int i=0;i<4;i++){uint8_t x=(B>>(4*i))&15; while(x){int b=31-__builtin_clz(x);if(pv[b])x^=pv[b];else{pv[b]=x;rk++;break;}}}
        if (rk == 4) { slice_aut_a[naut] = A; aut_B[naut] = B; aut_C[naut] = C; naut++; }
    }
    return naut;
}
static uint32_t act_P1(uint16_t B, uint16_t C, uint32_t P24) {
    uint8_t val[16];
    for(int y=0;y<16;y++){uint8_t by=mv4(B,y), out=0; for(int r=0;r<4;r++){int s=0; for(int k=0;k<6;k++) if((P24>>(6*r+k))&1) if(((by>>PR4[k][0])&1)&&((by>>PR4[k][1])&1)) s^=1; if(s) out|=(1u<<r);} val[y]=mv4(C,out);}
    uint32_t res=0; for(int k=0;k<6;k++){int ep=1<<PR4[k][0],eq=1<<PR4[k][1]; uint8_t d=val[ep^eq]^val[ep]^val[eq]^val[0]; for(int r=0;r<4;r++) if((d>>r)&1) res|=(1u<<(6*r+k));} return res;
}
#include "21_branch3_slice.h"
#include "21_branch3_oracle.h"

static uint8_t vis[1 << 24];

int main(int argc, char **argv) {
    if (argc < 2) { printf("Usage: %s <ci 0..3> [nthreads=8] [start=0] [count=0(all)] [only_r0=0]\n", argv[0]); return 1; }
    int ci = atoi(argv[1]); if(getenv("A4W1")) G_A4W1=atoi(getenv("A4W1")); if(getenv("A4W2")) G_A4W2=atoi(getenv("A4W2")); G_DELTA = getenv("BRANCH3_DELTA") && atoi(getenv("BRANCH3_DELTA"));
    if (G_DELTA) { G_A4W1 = 2; G_A4W2 = 1; }
    printf("[08z] A4W1=%d A4W2=%d delta=%d\n", G_A4W1, G_A4W2, G_DELTA);
    int nthr = (argc > 2) ? atoi(argv[2]) : 8;
    int start_idx = (argc > 3) ? atoi(argv[3]) : 0;
    int req_count = (argc > 4) ? atoi(argv[4]) : 0;
    int only_r0   = (argc > 5) ? atoi(argv[5]) : 0;
    if (ci < 0 || ci > 3 || start_idx < 0 || req_count < 0 || only_r0 < 0 || only_r0 > 15 || nthr < 1 || nthr > 32) {
        fprintf(stderr, "Invalid class, orbit range, or runtime options\n");
        return 2;
    }

    for(int P=0;P<64;P++) for(int k=0;k<6;k++) if((P>>k)&1){PMAT[P][PR4[k][0]]|=(1u<<PR4[k][1]); PMAT[P][PR4[k][1]]|=(1u<<PR4[k][0]);}
    int c6_to_gC[64]; for(int i=0;i<64;i++) c6_to_gC[i]=-1;
    int nC36 = 0;
    for (int c6 = 0; c6 < 64; c6++) {
        uint8_t pv[4]={0}; int r=0; for(int i=0;i<4;i++){uint8_t v=PMAT[c6][i]; while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;r++;break;}}}
        if (r == 0 || r == 2) { c6_to_gC[c6] = nC36; C36_code[nC36] = (uint8_t)c6; memcpy(CMAT36[nC36], PMAT[c6], 4); nC36++; }
    }
    for (int a = 0; a < 36; a++) for (int b = 0; b < 36; b++) gC_xor[a][b] = (int8_t)c6_to_gC[C36_code[a] ^ C36_code[b]];
    for (int c = 0; c < NUM_C; ++c) C_radicals[c] = common_radical_directions(CMAT36[c]);
    for (int gC = 0; gC < NUM_C; gC++) {
        int nr = 0;
        for (int y = 1; y < 16; y++) {
            uint8_t v = 0;
            for (int i = 0; i < 4; i++) if (__builtin_parity(CMAT36[gC][i] & y)) v |= (1u << i);
            Cy36[gC][y] = v;
            if (gC > 0 && v == 0) Rad3_36[gC][nr++] = (uint8_t)y;
        }
    }
    for (int B = 0; B < 65536; B++) {
        uint8_t pv[4] = {0}; int r = 0;
        for (int i = 0; i < 4; i++) {
            uint8_t x = (uint8_t)((B >> (4 * i)) & 15);
            while (x) { int b = 31 - __builtin_clz(x); if (pv[b]) x ^= pv[b]; else { pv[b] = x; r++; break; } }
        }
        B_rk3[B] = (uint8_t)(r == 3);
    }
    for (int r0 = 1; r0 <= 15; r0++) {
        uint8_t basis[3], pv[6]={0}; int nb = 0;
        for (int gC = 1; gC < 36 && nb < 3; gC++) {
            int inker = 1; for(int i=0;i<4;i++) if(__builtin_parity(CMAT36[gC][i]&r0)){inker=0;break;}
            if (!inker) continue;
            uint8_t v = C36_code[gC], orig = v;
            while(v){int b=31-__builtin_clz(v); if(pv[b])v^=pv[b]; else{pv[b]=v; basis[nb++]=orig; break;}}
        }
        r0_maps[r0][0] = 0;
        for(int m=1;m<8;m++){uint8_t c6=0; for(int b=0;b<3;b++) if((m>>b)&1) c6^=basis[b]; r0_maps[r0][m]=(uint8_t)c6_to_gC[c6];}
    }

    memset(G_BASE, 0, sizeof(G_BASE));
    G_BASE[0][5]|=(1u<<6); G_BASE[0][6]|=(1u<<5); G_BASE[1][4]|=(1u<<6); G_BASE[1][6]|=(1u<<4); G_BASE[2][4]|=(1u<<5); G_BASE[2][5]|=(1u<<4);
    for(int r=0;r<4;r++) for(int i=0;i<4;i++) for(int j=0;j<4;j++) if((ORB_M4[ci][j]>>(4*r+i))&1){G_BASE[r][4+i]^=(1u<<j); G_BASE[r][j]^=(1u<<(4+i));}
    uint8_t Bu[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Bu[u][i]=Bu[pr][i]^G_BASE[b][i];}
    uint64_t ok64[16]={0};
    for(int u=1;u<16;u++) for(int P=0;P<64;P++){uint8_t M[8]; memcpy(M,Bu[u],8); for(int k=0;k<6;k++) if((P>>k)&1){int a=PR4[k][0],b=PR4[k][1]; M[a]^=(1u<<b); M[b]^=(1u<<a);} uint64_t m64; memcpy(&m64,M,8); {int rr=rk8_fast64(m64); if(rr==6||(G_A4W1&&rr==4)) ok64[u]|=(1ULL<<P);}}

    uint16_t aut_B[4096], aut_C[4096]; int naut = find_aut_alt3(ci, aut_B, aut_C);
    uint32_t *vl=(uint32_t*)malloc((size_t)(1u << 24) * sizeof(uint32_t)); int nv=0; memset(vis,0,sizeof(vis));
    for(int p0=0;p0<64;p0++) if((ok64[1]>>p0)&1)
    for(int p1=0;p1<64;p1++) if(((ok64[2]>>p1)&1)&&((ok64[3]>>(p0^p1))&1))
    for(int p2=0;p2<64;p2++){
        if(!((ok64[4]>>p2)&1)||!((ok64[5]>>(p0^p2))&1)||!((ok64[6]>>(p1^p2))&1)||!((ok64[7]>>(p0^p1^p2))&1)) continue;
        for(int p3=0;p3<64;p3++){
            if(!((ok64[8]>>p3)&1)||!((ok64[9]>>(p0^p3))&1)||!((ok64[10]>>(p1^p3))&1)||!((ok64[11]>>(p0^p1^p3))&1)||!((ok64[12]>>(p2^p3))&1)||!((ok64[13]>>(p0^p2^p3))&1)||!((ok64[14]>>(p1^p2^p3))&1)||!((ok64[15]>>(p0^p1^p2^p3))&1)) continue;
            uint8_t Pu[16]={0,(uint8_t)p0,(uint8_t)p1,(uint8_t)(p0^p1),(uint8_t)p2,(uint8_t)(p0^p2),(uint8_t)(p1^p2),(uint8_t)(p0^p1^p2),(uint8_t)p3,(uint8_t)(p0^p3),(uint8_t)(p1^p3),(uint8_t)(p0^p1^p3),(uint8_t)(p2^p3),(uint8_t)(p0^p2^p3),(uint8_t)(p1^p2^p3),(uint8_t)(p0^p1^p2^p3)};
            uint64_t m1[4]={0}; int coll=0;
            for(int u=1;u<16;u++){uint8_t M[8]; memcpy(M,Bu[u],8); for(int k=0;k<6;k++) if((Pu[u]>>k)&1){int a=PR4[k][0],b=PR4[k][1]; M[a]^=(1u<<b); M[b]^=(1u<<a);} uint64_t km[4]; rk8_and_ker(M,km); if(!disj4(m1,km)){coll=1;break;} for(int w=0;w<4;w++) m1[w]|=km[w];}
            if(coll || (m1[0]&0xffff)!=0) continue;
            uint32_t P=(uint32_t)(p0|(p1<<6)|(p2<<12)|(p3<<18));
            uint8_t Mr[4][4]={{0}}; for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P>>(6*r+k))&1){Mr[r][PR4[k][0]]|=(1u<<PR4[k][1]); Mr[r][PR4[k][1]]|=(1u<<PR4[k][0]);}
            uint16_t eligible = rank3_directions(Mr);
            if (!eligible || (!G_DELTA && eligible != 0xfffe)) continue;
            int has_rank4 = 0;
            if (G_A4W1) for (int u = 1; u < 16; ++u) {
                uint8_t M[8];
                memcpy(M, Bu[u], 8);
                for (int k = 0; k < 6; ++k) if ((Pu[u] >> k) & 1) {
                    int a = PR4[k][0], b = PR4[k][1];
                    M[a] ^= 1u << b;
                    M[b] ^= 1u << a;
                }
                uint64_t m64;
                memcpy(&m64, M, 8);
                if (rk8_fast64(m64) == 4) { has_rank4 = 1; break; }
            }
            if (G_A4W1 == 1 && !has_rank4) continue;
            /* Both-rank-6 candidates with every direction eligible were archived.
               A rank-4 component on either side can be put on W1 by swapping. */
            if (G_DELTA && !has_rank4 && eligible == 0xfffe) continue;
            vl[nv++] = P;
            vis[P] = 1;
        }
    }
    G_ORBS=(uint32_t*)malloc(nv*sizeof(uint32_t));
    G_R0_MASK=(uint16_t*)malloc(nv*sizeof(uint16_t));
    int norbs=0;
    for(int i=0;i<nv;i++){
        uint32_t P=vl[i]; if(vis[P]!=1) continue;
        G_ORBS[norbs]=P;
        uint16_t stab_B[64]; int nstab=0;
        for(int g=0;g<naut;g++){
            uint32_t img=act_P1(aut_B[g],aut_C[g],P);
            vis[img]=2;
            if(img==P) stab_B[nstab++]=aut_B[g];
        }
        uint8_t Mr[4][4]={{0}};
        for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P>>(6*r+k))&1){Mr[r][PR4[k][0]]|=(1u<<PR4[k][1]); Mr[r][PR4[k][1]]|=(1u<<PR4[k][0]);}
        uint16_t elig = rank3_directions(Mr), rem = elig, reps = 0;
        for(int r0=1;r0<16;r0++){
            if(!(rem & (1u<<r0))) continue;
            reps |= (uint16_t)(1u<<r0);
            for(int s=0;s<nstab;s++) rem &= (uint16_t)~(1u<<mv4(stab_B[s],(uint8_t)r0));
        }
        G_R0_MASK[norbs++] = G_DELTA ? reps : elig;
    }
    free(vl);

    G_START = start_idx;
    G_END = (req_count > 0 && start_idx + req_count < norbs) ? (start_idx + req_count) : norbs;
    G_R0_LO = (only_r0 > 0) ? only_r0 : 1;
    G_R0_HI = (only_r0 > 0) ? only_r0 : 15;
    atomic_store(&G_NEXT, G_START);
    clock_gettime(CLOCK_MONOTONIC, &G_T0);

    printf("ALT3_ALT3_M5_V3 ci=%d: |Aut|=%d | valid P1=%d | EXACT Aut-orbits=%d | orbs[0]=0x%06x | [%d..%d) x r0=[%d..%d] on %d threads...\n",
           ci, naut, nv, norbs, (norbs ? G_ORBS[0] : 0u), G_START, G_END, G_R0_LO, G_R0_HI, nthr);
    fflush(stdout);
    if (G_DELTA) {
        slice_class = ci;
        prepare_slices();
    }
    if (getenv("ORACLE")) {
        build_gl(); long pairs=0, agree=0, rej=0; 
        for(int i=G_START;i<G_END;i++){ uint32_t P=G_ORBS[i];
            uint8_t F1[4][8]; build_forms(ci,F1);
            for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P>>(6*r+k))&1){int a=PR4[k][0],b=PR4[k][1]; F1[r][a]^=1u<<b; F1[r][b]^=1u<<a;}
            uint8_t Mr[4][4]={{0}}; for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P>>(6*r+k))&1){Mr[r][PR4[k][0]]|=(1u<<PR4[k][1]); Mr[r][PR4[k][1]]|=(1u<<PR4[k][0]);}
            uint16_t elig=rank3_directions(Mr);
            uint16_t fast=slice_survivors(P,ci,elig), slow=0;
            for(int r0=1;r0<16;r0++) if((elig>>r0)&1){ if(oracle(F1,r0)) slow|=1u<<r0; pairs++; if(!((slow>>r0)&1)) rej++; }
            if(fast==slow) agree++; else printf("MISMATCH ci=%d i=%d P=%06x elig=%04x fast=%04x slow=%04x\n",ci,i,P,elig,fast,slow);
        }
        printf("ORACLE ci=%d [%d..%d) orbits_agree=%ld/%d pairs=%ld rejected=%ld\n",ci,G_START,G_END,agree,G_END-G_START,pairs,rej);
        return 0;
    }
    if (getenv("BRANCH3_LIST")) {
        if (G_DELTA) report_slice_work(ci, G_ORBS, G_R0_MASK, G_START, G_END);
        return 0;
    }

    pthread_t th[32];
    for (int t = 0; t < nthr; t++) if (pthread_create(&th[t], NULL, worker, NULL)) abort();
    for (int t = 0; t < nthr; t++) pthread_join(th[t], NULL);
    struct timespec t1; clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (t1.tv_sec - G_T0.tv_sec) + 1e-9*(t1.tv_nsec - G_T0.tv_nsec);
    printf("[08z] rank-4 W2 pool entries: %lld\n",(long long)atomic_load(&G_R4POOL)); printf("==> M5_V3 DONE ci=%d [%d..%d) r0=[%d..%d] in %.2fs (%.2f orb/s): 3D_B=%lld(max=%d) 3D_A=%lld(max=%d) | 4D_ANY=%lld+%lld | 4D_ge170=%lld+%lld!!\n",
           ci, G_START, G_END, G_R0_LO, G_R0_HI, sec, (G_END-G_START)/sec,
           (long long)atomic_load(&G_3DB), (int)atomic_load(&G_MAX3DB),
           (long long)atomic_load(&G_3DA), (int)atomic_load(&G_MAX3DA),
           (long long)atomic_load(&G_4DB_ANY), (long long)atomic_load(&G_4DA_ANY),
           (long long)atomic_load(&G_4DB_170), (long long)atomic_load(&G_4DA_170));
    return 0;
}
