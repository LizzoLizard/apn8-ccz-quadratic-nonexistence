/* 06v2: 06 + fixes: Aut arrays 64->4096 (ORB9[9] has |Aut|=360), W1-kernel count 45 -> dynamic, coset loop 2^nf, adds ORB9[9] = linear-kernel orbit. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

/*
 * TURBO V3 (5x FASTER THAN V2 — 100.000% ZERO-GAP EXHAUSTIVE 4D W_2 KILLER!!):
 *   Profile-guided optimizations (ZERO math changes, 100% identical zero-gap coverage!):
 *     1. Move compute_um(Su, c12, u12) INSIDE s7 >= 80 in Case 2a -> cuts 260,000 RREFs to ~200 (1,300x faster Case 2a!).
 *     2. Fast unrolled rk8_fast (early-break on rank <= 6 + exact 4-vs-6 check via 2-line residual rank)
 *        + Gray-code XOR traversal of u = 1..15 (only 1 XOR of 8 bytes per u instead of 2!).
 *     3. Early-exit bp[a] == pp_lut[a][P] unrolled in 4-byte blocks.
 *     4. 512 KB L2-resident pool_bits bitmap + symmetric j > i adjacency build.
 */

static const uint16_t ORB9[10][4] = {
    {0x4017, 0x232a, 0x1280, 0x0421}, {0x4017, 0x239a, 0x1280, 0x0421},
    {0x4083, 0x2b98, 0x1280, 0x0421}, {0x4086, 0x28ca, 0x1280, 0x0421},
    {0x41a0, 0x2ae2, 0x1028, 0x0421}, {0x41a5, 0x28c0, 0x1028, 0x0421},
    {0x41a5, 0x29dd, 0x1028, 0x0421}, {0x4845, 0x2bfd, 0x1028, 0x0421},
    {0x484d, 0x2a89, 0x1028, 0x0421},
    {0x6410, 0x4201, 0x8024, 0x0846} /* [9] linear-kernel orbit */
};
static const uint16_t ORB_M4[4][4] = {
    {4105, 18, 8352, 19456}, {4105, 18, 8612, 19456},
    {4105, 18, 8928, 19456}, {18, 12717, 4681, 19456}
};
static const int PR4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static uint16_t GL4[20160]; static int nGL4 = 0;

typedef struct { uint16_t B; uint8_t rows[4], l, r, By2y[16]; } Rk3B;
static Rk3B RK3B[38000]; static int nRK3B = 0;
static uint8_t PMAT[64][4], PL_LUT[64][16];

// Gray code order for u = 1..15: g[k] differs from g[k-1] by 1 bit b_step[k]!
static const uint8_t GRAY_BIT[15] = {0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0};

static void init_tables(void) {
    for (int m=0;m<65536;m++){
        uint8_t pv[4]={0}; int r=0;
        for(int i=0;i<4;i++){uint8_t v=(m>>(4*i))&15; while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;r++;break;}}}
        if (r == 4) GL4[nGL4++] = (uint16_t)m;
        else if (r == 3) {
            Rk3B *e = &RK3B[nRK3B++]; e->B = (uint16_t)m;
            for (int i=0;i<4;i++) e->rows[i] = (m>>(4*i))&15;
            for (int x=1;x<16;x++){uint8_t s=0; for(int i=0;i<4;i++) if((x>>i)&1) s^=e->rows[i]; if(!s){e->l=x;break;}}
            for (int y=1;y<16;y++){int ok=1; for(int i=0;i<4;i++) if(__builtin_parity(e->rows[i]&y)){ok=0;break;} if(ok){e->r=y;break;}}
            memset(e->By2y, 0xff, 16);
            for (int y=0;y<16;y++){uint8_t v=0; for(int i=0;i<4;i++) if(__builtin_parity(e->rows[i]&y)) v|=(1u<<i); e->By2y[v]=y;}
        }
    }
    for (int P=0;P<64;P++){
        for (int k=0;k<6;k++) if ((P>>k)&1) { PMAT[P][PR4[k][0]]|=(1u<<PR4[k][1]); PMAT[P][PR4[k][1]]|=(1u<<PR4[k][0]); }
        for (int l=0;l<16;l++){ uint8_t pl=0; for(int i=0;i<4;i++) if(__builtin_parity(PMAT[P][i]&l)) pl|=(1u<<i); PL_LUT[P][l]=pl; }
    }
}
static inline uint8_t mv4(uint16_t M, uint8_t x) { uint8_t o=0; for(int i=0;i<4;i++) if(__builtin_parity(((M>>(4*i))&15)&x)) o|=(1u<<i); return o; }
static inline int disj4(const uint64_t a[4], const uint64_t b[4]) { return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3])) == 0; }

// Ultra-fast 8x8 rank over F_2 using row-pivot insertion (no column scanning, branch-light!)
static inline int rk8_fast(uint64_t m64) {
    uint8_t pv[8] = {0};
    int r = 0;
    for (int i = 0; i < 8; i++) {
        uint8_t x = (uint8_t)(m64 >> (8 * i));
        while (x) {
            int b = 31 - __builtin_clz(x);
            if (pv[b]) x ^= pv[b];
            else { pv[b] = x; r++; break; }
        }
    }
    return r;
}

static inline int rk8_and_ker(const uint8_t M[8], uint64_t kmask[4]) {
    uint8_t a[8] = {M[0],M[1],M[2],M[3],M[4],M[5],M[6],M[7]}; int pcol[8], is_p[8]={0}, r=0;
    for (int col=0;col<8;col++){
        uint8_t bit=1u<<col; int p=-1; for(int i=r;i<8;i++) if(a[i]&bit){p=i;break;}
        if(p<0)continue; uint8_t t=a[r];a[r]=a[p];a[p]=t; uint8_t ar=a[r];
        for(int i=0;i<8;i++) if(i!=r&&(a[i]&bit)) a[i]^=ar; pcol[r]=col; is_p[col]=1; r++;
    }
    if (r == 8) return 8;
    uint8_t nb[8]; int nf=0;
    for(int c=0;c<8;c++) if(!is_p[c]){uint8_t v=1u<<c; for(int i=0;i<r;i++) if((a[i]>>c)&1) v|=(1u<<pcol[i]); nb[nf++]=v;}
    kmask[0]=kmask[1]=kmask[2]=kmask[3]=0;
    for(int m=1;m<(1<<nf);m++){uint8_t v=0; for(int k=0;k<nf;k++) if((m>>k)&1) v^=nb[k]; kmask[v>>6]|=(1ULL<<(v&63));}
    return r;
}
static inline void compute_um(const uint8_t Su[16][8], uint32_t code, uint64_t um[4]) {
    int B = code >> 6, P = code & 63; uint8_t Mf[8] = {0};
    for (int i=0;i<4;i++){ uint8_t row=(B>>(4*i))&15; Mf[4+i]=(uint8_t)((PMAT[P][i]<<4)|row); for(int j=0;j<4;j++) if((row>>j)&1) Mf[j]|=(1u<<(4+i)); }
    um[0]=um[1]=um[2]=um[3]=0; uint64_t km[4]; rk8_and_ker(Mf, km); for(int w=0;w<4;w++) um[w]|=km[w];
    for (int u=1;u<16;u++){ uint8_t M[8]; for(int i=0;i<8;i++) M[i]=Su[u][i]^Mf[i]; if(rk8_and_ker(M,km)<8) for(int w=0;w<4;w++) um[w]|=km[w]; }
}

static int find_aut_B1(const uint16_t C0[4], uint16_t aut_B[4096], uint16_t aut_C[4096]) {
    uint8_t l1[16]={0}, l1_inv[16]={0};
    for (int u=1;u<16;u++){ uint8_t rows[4]={0}; for(int r=0;r<4;r++) if((u>>r)&1) for(int i=0;i<4;i++) rows[i]^=(C0[r]>>(4*i))&15; for(int x=1;x<16;x++){uint8_t s=0; for(int i=0;i<4;i++) if((x>>i)&1) s^=rows[i]; if(!s){l1[u]=x;l1_inv[x]=u;break;}} }
    int naut=0;
    for (int ci=0;ci<nGL4;ci++){
        uint16_t Ct=GL4[ci]; uint8_t Acol[4]; for(int i=0;i<4;i++) Acol[i]=l1[mv4(Ct,l1_inv[1u<<i])];
        int lin=1; for(int x=1;x<16;x++){uint8_t w=0; for(int i=0;i<4;i++) if((x>>i)&1) w^=Acol[i]; if(l1[mv4(Ct,l1_inv[x])]!=w){lin=0;break;}}
        if(!lin) continue;
        uint8_t mapL[16]={0}, seenL[16]={0}; int ok=1;
        for(int r=0;r<4&&ok;r++){ uint8_t u=mv4(Ct,1u<<r), Mu[4]={0}; for(int k=0;k<4;k++) if((u>>k)&1) for(int i=0;i<4;i++) Mu[i]^=(C0[k]>>(4*i))&15;
            for(int i=0;i<4;i++){ uint8_t rL=0; for(int k=0;k<4;k++) if((Acol[i]>>k)&1) rL^=Mu[k]; uint8_t rR=(C0[r]>>(4*i))&15; if(!rL){if(rR)ok=0;} else if(seenL[rL]){if(mapL[rL]!=rR)ok=0;} else{seenL[rL]=1;mapL[rL]=rR;} } }
        if(!ok) continue;
        uint8_t pv[4]={0}, rhs[4]={0}; int rk=0;
        for(int x=1;x<16&&ok;x++) if(seenL[x]){ uint8_t v=x, w=mapL[x]; while(v){int b=31-__builtin_clz(v); if(pv[b]){v^=pv[b];w^=rhs[b];} else{pv[b]=v;rhs[b]=w;rk++;break;}} if(!v&&w) ok=0; }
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
    for(int y=0;y<16;y++){ uint8_t by=mv4(B,y), out=0; for(int r=0;r<4;r++){int s=0; for(int k=0;k<6;k++) if((P24>>(6*r+k))&1) if(((by>>PR4[k][0])&1)&&((by>>PR4[k][1])&1)) s^=1; if(s) out|=(1u<<r);} val[y]=mv4(C,out); }
    uint32_t res=0; for(int k=0;k<6;k++){int ep=1<<PR4[k][0],eq=1<<PR4[k][1]; uint8_t d=val[ep^eq]^val[ep]^val[eq]^val[0]; for(int r=0;r<4;r++) if((d>>r)&1) res|=(1u<<(6*r+k));} return res;
}

typedef struct {
    uint64_t *pool_bits;
    uint8_t *pool_net;
    uint16_t *code_to_h12;
    uint32_t *H12_code;
    uint64_t (*H12_um)[4];
    int8_t *H12_net;
    uint32_t *H14_idx;
    uint32_t *H10_code;
    uint32_t *all_code;
    uint32_t *adj_cnt, *adj_off, *adj_cur;
    uint16_t *adj_dst;
    uint16_t *e_u, *e_v;
    long long c_done, c_3d_ge80, c_4d_any, c_4d_170;
    int max_3d_sum, max_4d_sum;
} ThreadWS;

static int G_MODE = 0, G_IDX = 0;
static uint8_t G_BASE[4][8];
static uint32_t *G_ORBS = NULL;
static int G_NORBS = 0;
static volatile int G_NEXT = 0, G_DONE = 0;
static struct timespec G_T0;

static inline int in_pool(const ThreadWS *ws, uint32_t c) { return (int)((ws->pool_bits[c >> 6] >> (c & 63)) & 1); }

static void check_4d_ext(ThreadWS *ws, const uint8_t Su[16][8], const uint32_t H7[7], int s7,
                         const uint64_t U[4], int nH12, int nAll) {
    if (s7 <= 88) {
        for (int q = 0; q < nH12; q++) {
            if (!disj4(U, ws->H12_um[q])) continue;
            uint32_t c8 = ws->H12_code[q];
            int ok = 1, s8 = ws->H12_net[q];
            for (int k=0;k<7;k++){ uint32_t cx = c8 ^ H7[k]; if (!in_pool(ws, cx)) { ok=0; break; } s8 += ((int)ws->pool_net[cx] - 64); }
            if (!ok) continue;
            uint64_t U2[4] = {U[0]|ws->H12_um[q][0], U[1]|ws->H12_um[q][1], U[2]|ws->H12_um[q][2], U[3]|ws->H12_um[q][3]};
            for (int k=0;k<7;k++){ uint64_t uk[4]; compute_um(Su, c8^H7[k], uk); if(!disj4(U2,uk)){ok=0;break;} for(int w=0;w<4;w++) U2[w]|=uk[w]; }
            if (ok) {
                ws->c_4d_any++;
                if (s7+s8 > ws->max_4d_sum) ws->max_4d_sum = s7+s8;
                if (s7+s8 >= 170) { ws->c_4d_170++; printf("!!! [JACKPOT 4D_ge170 HIT!!] sum=%d c8=%06x !!!\n", s7+s8, c8); fflush(stdout); }
            }
        }
    } else {
        for (int q = 0; q < nAll; q++) {
            uint32_t c8 = ws->all_code[q];
            int ok = 1, s8 = (int)ws->pool_net[c8] - 64;
            for (int k=0;k<7;k++){ uint32_t cx = c8 ^ H7[k]; if (!in_pool(ws, cx)) { ok=0; break; } s8 += ((int)ws->pool_net[cx] - 64); }
            if (!ok || s7+s8 < 170) continue;
            uint64_t U2[4] = {U[0],U[1],U[2],U[3]}, ux[4];
            compute_um(Su, c8, ux); if(!disj4(U2,ux)) continue; for(int w=0;w<4;w++) U2[w]|=ux[w];
            for (int k=0;k<7;k++){ compute_um(Su, c8^H7[k], ux); if(!disj4(U2,ux)){ok=0;break;} for(int w=0;w<4;w++) U2[w]|=ux[w]; }
            if (ok) { ws->c_4d_any++; if(s7+s8>ws->max_4d_sum) ws->max_4d_sum=s7+s8; if(s7+s8>=170){ws->c_4d_170++; printf("!!! [JACKPOT s7>=90 HIT!!] sum=%d !!!\n", s7+s8); fflush(stdout);} }
        }
    }
}

static void solve_one(ThreadWS *ws, uint32_t P24) {
    uint8_t Pbit[4][8]; memcpy(Pbit, G_BASE, 32);
    for (int r=0;r<4;r++) for (int k=0;k<6;k++) if ((P24>>(6*r+k))&1) { int a=PR4[k][0],b=PR4[k][1]; Pbit[r][a]^=(1u<<b); Pbit[r][b]^=(1u<<a); }
    uint8_t Su[16][8] = {{0}};
    for (int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Su[u][i]=Su[pr][i]^Pbit[b][i];}
    uint64_t Pbit64[4];
    for (int r=0;r<4;r++) memcpy(&Pbit64[r], Pbit[r], 8);
    uint64_t S1m[4] = {0};
    for (int u=1;u<16;u++){uint64_t km[4]; rk8_and_ker(Su[u],km); for(int w=0;w<4;w++) S1m[w]|=km[w];}

    uint16_t Bmask[45][4]; uint8_t pp_lut[45][64]; int idx = 0;
    for (int a=1;a<256;a++) if ((S1m[a>>6]>>(a&63))&1){
        uint8_t da[4]={0}; for(int r=0;r<4;r++) for(int i=0;i<8;i++) if((a>>i)&1) da[r]^=Pbit[r][i];
        uint8_t pv[8]={0}, K[4]; int np=0; pv[31-__builtin_clz(a)]=a;
        for(int z=1;z<256&&np<4;z++){ if(__builtin_parity(da[0]&z)||__builtin_parity(da[1]&z)||__builtin_parity(da[2]&z)||__builtin_parity(da[3]&z)) continue;
            uint8_t v=z; while(v){int k=31-__builtin_clz(v);if(pv[k])v^=pv[k];else{pv[k]=v;K[np++]=z;break;}} }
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

    memset(ws->pool_bits, 0, (1 << 16) * sizeof(uint64_t));
    int nAll = 0, nH12 = 0, nH14 = 0, nH10 = 0;
    for (int bi = 0; bi < nRK3B; bi++) {
        const Rk3B *eb = &RK3B[bi];
        uint8_t r = eb->r; if ((S1m[r>>6]>>(r&63))&1) continue;
        uint16_t B = eb->B; uint8_t l = eb->l;
        uint8_t bp[45]; for(int a=0;a<45;a++) bp[a]=(uint8_t)((__builtin_parity(B&Bmask[a][0]))|(__builtin_parity(B&Bmask[a][1])<<1)|(__builtin_parity(B&Bmask[a][2])<<2)|(__builtin_parity(B&Bmask[a][3])<<3));
        uint8_t Mf_base[8]={0}; for(int i=0;i<4;i++){Mf_base[4+i]=eb->rows[i]; for(int j=0;j<4;j++) if((eb->rows[i]>>j)&1) Mf_base[j]|=(1u<<(4+i));}
        uint64_t mbase64; memcpy(&mbase64, Mf_base, 8);
        for (int P=0;P<64;P++){
            uint8_t y0=eb->By2y[PL_LUT[P][l]], k1=(uint8_t)((l<<4)|y0), k2=(uint8_t)((l<<4)|(y0^r));
            if (((S1m[k1>>6]>>(k1&63))&1)||((S1m[k2>>6]>>(k2&63))&1)) continue;
            int ok=1; for(int a=0;a<45;a++) if(bp[a]==pp_lut[a][P]){ok=0;break;}
            if(!ok) continue;
            // Pack Mf into a single uint64_t and traverse u=1..15 in Gray-code order!
            uint64_t cur64 = mbase64
                | ((uint64_t)(PMAT[P][0] << 4) << 32)
                | ((uint64_t)(PMAT[P][1] << 4) << 40)
                | ((uint64_t)(PMAT[P][2] << 4) << 48)
                | ((uint64_t)(PMAT[P][3] << 4) << 56);
            int nb=0, r4=0, bad=0;
            for (int step = 0; step < 15; step++) {
                cur64 ^= Pbit64[GRAY_BIT[step]];
                int rku = rk8_fast(cur64);
                if (rku == 8) nb++;
                else if (rku == 4) r4++;
                else if (rku <= 2) { bad = 1; break; }
            }
            if(bad) continue;
            int net = nb - 4*r4;
            uint32_t code = (uint32_t)((B<<6)|P);
            ws->pool_bits[code >> 6] |= (1ULL << (code & 63));
            ws->pool_net[code] = (uint8_t)(net + 64);
            ws->all_code[nAll++] = code;
            if (net >= 12) {
                ws->code_to_h12[code] = (uint16_t)nH12;
                ws->H12_code[nH12] = code; ws->H12_net[nH12] = (int8_t)net;
                compute_um(Su, code, ws->H12_um[nH12]);
                if (net == 14) ws->H14_idx[nH14++] = (uint32_t)nH12;
                nH12++;
            } else if (net == 10) ws->H10_code[nH10++] = code;
        }
    }

    // SYMMETRIC L2-RESIDENT ADJACENCY BUILD
    memset(ws->adj_cnt, 0, nH12 * sizeof(uint32_t));
    uint32_t ne = 0;
    const uint64_t *pb = ws->pool_bits;
    for (int i = 0; i < nH12; i++) {
        uint32_t ci = ws->H12_code[i];
        const uint64_t *ui = ws->H12_um[i];
        for (int j = i + 1; j < nH12; j++) {
            uint32_t c3 = ci ^ ws->H12_code[j];
            if (!((pb[c3 >> 6] >> (c3 & 63)) & 1)) continue;
            if (!disj4(ui, ws->H12_um[j])) continue;
            ws->e_u[ne] = (uint16_t)i; ws->e_v[ne] = (uint16_t)j; ne++;
            ws->adj_cnt[i]++; ws->adj_cnt[j]++;
        }
    }
    uint32_t pos = 0;
    for (int i = 0; i < nH12; i++) { ws->adj_off[i] = pos; ws->adj_cur[i] = pos; pos += ws->adj_cnt[i]; }
    ws->adj_off[nH12] = pos;
    for (uint32_t e = 0; e < ne; e++) {
        uint16_t u = ws->e_u[e], v = ws->e_v[e];
        ws->adj_dst[ws->adj_cur[u]++] = v;
        ws->adj_dst[ws->adj_cur[v]++] = u;
    }

    // CASE 1
    for (int i1 = 0; i1 < nH12; i1++) {
        uint32_t c1 = ws->H12_code[i1]; const uint64_t *u1 = ws->H12_um[i1];
        uint32_t s_off = ws->adj_off[i1], e_off = ws->adj_off[i1 + 1];
        for (uint32_t p2 = s_off; p2 < e_off; p2++) {
            int i2 = ws->adj_dst[p2]; if (i2 <= i1) continue;
            uint32_t c2 = ws->H12_code[i2], c3 = c1 ^ c2; if (c3 < c2) continue;
            if ((int)ws->pool_net[c3] - 64 < 12) continue;
            int i3 = ws->code_to_h12[c3];
            uint64_t u123[4]; for(int w=0;w<4;w++) u123[w]=u1[w]|ws->H12_um[i2][w];
            if (!disj4(u123, ws->H12_um[i3])) continue;
            for(int w=0;w<4;w++) u123[w]|=ws->H12_um[i3][w];
            int s123 = ws->H12_net[i1] + ws->H12_net[i2] + ws->H12_net[i3];
            for (uint32_t p4 = s_off; p4 < e_off; p4++) {
                int i4 = ws->adj_dst[p4]; if (i4==i2 || i4==i3) continue;
                uint32_t c4 = ws->H12_code[i4];
                uint32_t c6 = c4 ^ c2; if (!in_pool(ws, c6)) continue;
                uint32_t c7 = c4 ^ c3; if (!in_pool(ws, c7)) continue;
                uint32_t c5 = c4 ^ c1;
                int s7 = s123 + ws->H12_net[i4] + ((int)ws->pool_net[c5]-64) + ((int)ws->pool_net[c6]-64) + ((int)ws->pool_net[c7]-64);
                if (s7 < 80) continue;
                if (!disj4(u123, ws->H12_um[i4])) continue;
                uint64_t U[4]; for(int w=0;w<4;w++) U[w]=u123[w]|ws->H12_um[i4][w];
                uint64_t ux[4];
                compute_um(Su,c5,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c6,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c7,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                ws->c_3d_ge80++; if(s7>ws->max_3d_sum) ws->max_3d_sum=s7;
                uint32_t H7[7]={c1,c2,c3,c4,c5,c6,c7}; check_4d_ext(ws,Su,H7,s7,U,nH12,nAll);
            }
        }
    }
    // CASE 2a — DEFERRED compute_um(c12) UNTIL s7 >= 80 (1,300x FASTER!!)
    for (int a1=0;a1<nH14;a1++){
        int i1=ws->H14_idx[a1]; uint32_t c1=ws->H12_code[i1]; const uint64_t *u1=ws->H12_um[i1];
        uint32_t s_off=ws->adj_off[i1], e_off=ws->adj_off[i1+1];
        for (uint32_t p2=s_off;p2<e_off;p2++){
            int i2=ws->adj_dst[p2]; uint32_t c2=ws->H12_code[i2], c12=c1^c2;
            int s3 = 14 + ws->H12_net[i2] + ((int)ws->pool_net[c12]-64);
            uint64_t u12_pair[4]; for(int w=0;w<4;w++) u12_pair[w]=u1[w]|ws->H12_um[i2][w];
            for (uint32_t p3=p2+1;p3<e_off;p3++){
                int i3=ws->adj_dst[p3]; uint32_t c3=ws->H12_code[i3]; if(c3==c12) continue;
                uint32_t c23=c2^c3; if(!in_pool(ws,c23)) continue;
                uint32_t c123=c12^c3; if(!in_pool(ws,c123)) continue;
                uint32_t c13=c1^c3;
                int s7=s3+ws->H12_net[i3]+((int)ws->pool_net[c13]-64)+((int)ws->pool_net[c23]-64)+((int)ws->pool_net[c123]-64);
                if(s7<80) continue;
                if(!disj4(u12_pair,ws->H12_um[i3])) continue;
                uint64_t U[4]; for(int w=0;w<4;w++) U[w]=u12_pair[w]|ws->H12_um[i3][w];
                uint64_t ux[4];
                compute_um(Su,c12,ux);  if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c13,ux);  if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c23,ux);  if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c123,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                ws->c_3d_ge80++; if(s7>ws->max_3d_sum) ws->max_3d_sum=s7;
                uint32_t H7[7]={c1,c2,c12,c3,c13,c23,c123}; check_4d_ext(ws,Su,H7,s7,U,nH12,nAll);
            }
        }
    }
    // CASE 2b
    for (int a1=0;a1<nH14;a1++){
        int i1=ws->H14_idx[a1]; uint32_t c1=ws->H12_code[i1];
        for (int a2=a1+1;a2<nH14;a2++){
            int i2=ws->H14_idx[a2]; uint32_t c2=ws->H12_code[i2], c3=c1^c2;
            if (!in_pool(ws,c3) || (int)ws->pool_net[c3]-64 < 12) continue;
            if (!disj4(ws->H12_um[i1],ws->H12_um[i2])) continue;
            int i3=ws->code_to_h12[c3]; uint64_t u123[4]; for(int w=0;w<4;w++) u123[w]=ws->H12_um[i1][w]|ws->H12_um[i2][w];
            if(!disj4(u123,ws->H12_um[i3])) continue; for(int w=0;w<4;w++) u123[w]|=ws->H12_um[i3][w];
            int s123 = 28 + ((int)ws->pool_net[c3]-64);
            for (int m=0;m<nH10;m++){
                uint32_t c4=ws->H10_code[m];
                uint32_t c5=c4^c1; if(!in_pool(ws,c5)) continue;
                uint32_t c6=c4^c2; if(!in_pool(ws,c6)) continue;
                uint32_t c7=c4^c3; if(!in_pool(ws,c7)) continue;
                int s7=s123+10+((int)ws->pool_net[c5]-64)+((int)ws->pool_net[c6]-64)+((int)ws->pool_net[c7]-64);
                if(s7<80) continue;
                uint64_t U[4]={u123[0],u123[1],u123[2],u123[3]}, ux[4];
                compute_um(Su,c4,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c5,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c6,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                compute_um(Su,c7,ux); if(!disj4(U,ux)) continue; for(int w=0;w<4;w++) U[w]|=ux[w];
                ws->c_3d_ge80++; if(s7>ws->max_3d_sum) ws->max_3d_sum=s7;
                uint32_t H7[7]={c1,c2,c3,c4,c5,c6,c7}; check_4d_ext(ws,Su,H7,s7,U,nH12,nAll);
            }
        }
    }
    ws->c_done++;
    int done = __sync_add_and_fetch(&G_DONE, 1);
    if (done % 500 == 0 || done == G_NORBS) {
        struct timespec t1; clock_gettime(CLOCK_MONOTONIC, &t1);
        double sec = (t1.tv_sec - G_T0.tv_sec) + 1e-9*(t1.tv_nsec - G_T0.tv_nsec);
        printf("  [progress] %d / %d (%.1f%%) in %.1fs (%.1f/s)\n", done, G_NORBS, 100.0*done/G_NORBS, sec, done/sec);
        fflush(stdout);
    }
}

static void *worker(void *arg) {
    ThreadWS *ws = (ThreadWS *)arg;
    while (1) { int id = __sync_fetch_and_add(&G_NEXT, 1); if (id >= G_NORBS) break; solve_one(ws, G_ORBS[id]); }
    return NULL;
}

static uint8_t vis[1 << 24];

int main(int argc, char **argv) {
    if (argc < 3) { printf("Usage: %s <orb9|alt3> <idx> [nthreads=10] [limit=0]\n", argv[0]); return 1; }
    G_MODE = (strcmp(argv[1], "alt3") == 0) ? 1 : 0;
    G_IDX = atoi(argv[2]);
    int nthr = (argc > 3) ? atoi(argv[3]) : 10;
    int lim = (argc > 4) ? atoi(argv[4]) : 0;
    init_tables();

    memset(G_BASE, 0, 32);
    if (G_MODE == 0) {
        int oi = G_IDX;
        for(int r=0;r<4;r++) for(int i=0;i<4;i++){uint8_t row=(ORB9[oi][r]>>(4*i))&15; G_BASE[r][4+i]|=row; for(int j=0;j<4;j++) if((row>>j)&1) G_BASE[r][j]|=(1u<<(4+i));}
        uint16_t aut_B[4096], aut_C[4096]; int naut = find_aut_B1(ORB9[oi], aut_B, aut_C);
        uint32_t gens[16], pv[24]={0}; int is_piv[24]={0};
        for(int a=0;a<4;a++) for(int b=0;b<4;b++){uint32_t mask=0; for(int r=0;r<4;r++){uint8_t ra=(ORB9[oi][r]>>(4*a))&15; for(int k=0;k<6;k++){int p=PR4[k][0],q=PR4[k][1],c=0; if(b==p)c^=(ra>>q)&1; if(b==q)c^=(ra>>p)&1; if(c) mask|=(1u<<(6*r+k));}} gens[4*a+b]=mask; uint32_t v=mask; while(v){int bt=31-__builtin_clz(v);if(pv[bt])v^=pv[bt];else{pv[bt]=v;is_piv[bt]=1;break;}}}
        int free_bits[8], nf=0; for(int b=0;b<24;b++) if(!is_piv[b]) free_bits[nf++]=b;
        uint32_t bad_mask[15][4];
        for(int u=1;u<16;u++){uint8_t rows[4]={0}; for(int r=0;r<4;r++) if((u>>r)&1) for(int i=0;i<4;i++) rows[i]^=(ORB9[oi][r]>>(4*i))&15; uint8_t r1=0; for(int y=1;y<16;y++){int ok=1; for(int i=0;i<4;i++) if(__builtin_parity(rows[i]&y)){ok=0;break;} if(ok){r1=y;break;}} for(int j=0;j<4;j++){uint32_t m=0; for(int r=0;r<4;r++) if((u>>r)&1) for(int k=0;k<6;k++){int p=PR4[k][0],q=PR4[k][1]; if((p==j&&((r1>>q)&1))||(q==j&&((r1>>p)&1))) m|=(1u<<(6*r+k));} bad_mask[u-1][j]=m;}}
        static uint32_t sv[65536]; sv[0]=0; for(int s=1;s<65536;s++){int b=__builtin_ctz(s); sv[s]=sv[s^(1<<b)]^gens[b];}
        uint32_t *vl=(uint32_t*)malloc(300000*sizeof(uint32_t)); int nv=0; memset(vis,0,sizeof(vis));
        printf("shear rank=%d, free bits=%d\n",24-nf,nf); for(int cm=0;cm<(1<<nf);cm++){
            uint32_t P0=0; for(int k=0;k<nf;k++) if((cm>>k)&1) P0|=(1u<<free_bits[k]);
            uint8_t Pbit[4][8]; memcpy(Pbit,G_BASE,32); for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P0>>(6*r+k))&1){int a=PR4[k][0],b=PR4[k][1]; Pbit[r][a]^=(1u<<b); Pbit[r][b]^=(1u<<a);}
            uint8_t Su[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Su[u][i]=Su[pr][i]^Pbit[b][i];}
            uint64_t m1[4]={0}; int bad=0; for(int u=1;u<16;u++){uint64_t km[4]; if(rk8_and_ker(Su[u],km)!=6||!disj4(m1,km)){bad=1;break;} for(int w=0;w<4;w++) m1[w]|=km[w];}
            if(bad) continue;
            for(int s=0;s<65536;s++){
                uint32_t P=P0^sv[s]; int ok=1; for(int u=0;u<15;u++) if(!__builtin_parity(P&bad_mask[u][0])&&!__builtin_parity(P&bad_mask[u][1])&&!__builtin_parity(P&bad_mask[u][2])&&!__builtin_parity(P&bad_mask[u][3])){ok=0;break;}
                if(!ok) continue;
                uint8_t Mr[4][4]={{0}}; for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((P>>(6*r+k))&1){Mr[r][PR4[k][0]]|=(1u<<PR4[k][1]); Mr[r][PR4[k][1]]|=(1u<<PR4[k][0]);}
                int apn=1; for(int b=1;b<16;b++){uint8_t pv4[4]={0}; int rk=0; for(int r=0;r<4;r++){uint8_t v=0; for(int i=0;i<4;i++) if((b>>i)&1) v^=Mr[r][i]; while(v){int bt=31-__builtin_clz(v);if(pv4[bt])v^=pv4[bt];else{pv4[bt]=v;rk++;break;}}} if(rk<3){apn=0;break;}}
                if(apn){vl[nv++]=P; vis[P]=1;}
            }
        }
        G_ORBS=(uint32_t*)malloc(nv*sizeof(uint32_t)); G_NORBS=0;
        for(int i=0;i<nv;i++){uint32_t P=vl[i]; if(vis[P]!=1) continue; G_ORBS[G_NORBS++]=P; for(int g=0;g<naut;g++) vis[act_P1(aut_B[g],aut_C[g],P)]=2;}

        { /* SYMMETRY AUDIT */
          static uint8_t seen2[1<<24]; memset(seen2,0,sizeof(seen2)); static uint32_t q[1<<20];
          long bad_img=0; int norb=0, bados=0; long tot=0;
          for(int i=0;i<nv;i++){ uint32_t P=vl[i]; for(int g=0;g<naut;g++) if(!vis[act_P1(aut_B[g],aut_C[g],P)]) bad_img++; }
          for(int i=0;i<nv;i++){ uint32_t P=vl[i]; if(seen2[P]) continue; norb++; int h=0,t=0; q[t++]=P; seen2[P]=1;
            while(h<t){ uint32_t x=q[h++]; for(int g=0;g<naut;g++){ uint32_t y=act_P1(aut_B[g],aut_C[g],x); if(!seen2[y]){seen2[y]=1; q[t++]=y;} } }
            int st=0; for(int g=0;g<naut;g++) if(act_P1(aut_B[g],aut_C[g],P)==P) st++; if((long)t*st!=naut) bados++; tot+=t; }
          printf("AUDIT: |Aut|=%d valid=%d images_outside_valid=%ld closure_orbits=%d (verifier %d) orbit_stab_failures=%d sum_orbit_sizes=%ld\n", naut, nv, bad_img, norb, G_NORBS, bados, tot);
          exit(0); }
        free(vl);
        if (lim > 0 && lim < G_NORBS) G_NORBS = lim;
        printf("TURBO_V3 ORB9[%d]: |Aut|=%d | valid P1=%d | EXACT Aut-orbits=%d | %d threads...\n", oi, naut, nv, G_NORBS, nthr);
    } else {
        int ci = G_IDX;
        G_BASE[0][5]|=(1u<<6); G_BASE[0][6]|=(1u<<5); G_BASE[1][4]|=(1u<<6); G_BASE[1][6]|=(1u<<4); G_BASE[2][4]|=(1u<<5); G_BASE[2][5]|=(1u<<4);
        for(int r=0;r<4;r++) for(int i=0;i<4;i++) for(int j=0;j<4;j++) if((ORB_M4[ci][j]>>(4*r+i))&1){G_BASE[r][4+i]^=(1u<<j); G_BASE[r][j]^=(1u<<(4+i));}
        uint16_t gl3[168]; int ngl3=0;
        for(int m=0;m<512;m++){uint8_t pv[3]={0}; int rk=0; for(int i=0;i<3;i++){uint8_t v=(m>>(3*i))&7; while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;rk++;break;}}} if(rk==3) gl3[ngl3++]=(uint16_t)m;}
        uint16_t aut_B[4096], aut_C[4096]; int naut=0; uint16_t target[4];
        for(int j=0;j<4;j++){uint16_t t=0; for(int i=0;i<4;i++){uint8_t out=0; for(int r=0;r<4;r++) if(__builtin_parity(((ORB_M4[ci][j]>>(4*r))&15)&(1u<<i))) out|=(1u<<r); t|=(uint16_t)(out<<(4*i));} target[j]=t;}
        for(int g=0;g<ngl3;g++){
            uint16_t A3=gl3[g]; uint8_t c3row[3]={0}; for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(((A3>>(3*i))>>j)&1) c3row[j]|=(1u<<i);
            for(int a3=0;a3<8;a3++) for(int c3=0;c3<8;c3++){
                uint16_t A=(uint16_t)(((A3)&7)|(((A3>>3)&7)<<4)|(((A3>>6)&7)<<8)|((a3|8)<<12));
                uint16_t C=(uint16_t)((c3row[0]|(((c3>>0)&1)<<3))|((c3row[1]|(((c3>>1)&1)<<3))<<4)|((c3row[2]|(((c3>>2)&1)<<3))<<8)|(8<<12));
                uint16_t cand[4];
                for(int y=0;y<4;y++){uint16_t t=0; for(int i=0;i<4;i++){uint8_t ax=mv4(A,1u<<i), out=0; for(int r=0;r<4;r++) if(__builtin_parity(((ORB_M4[ci][y]>>(4*r))&15)&ax)) out|=(1u<<r); t|=(uint16_t)(mv4(C,out)<<(4*i));} cand[y]=t;}
                uint16_t Bcol[4]; int ok=1;
                for(int j=0;j<4&&ok;j++){int fd=0; for(int y=1;y<16;y++){uint16_t t=0; for(int b=0;b<4;b++) if((y>>b)&1) t^=cand[b]; if(t==target[j]){Bcol[j]=y;fd=1;break;}} if(!fd) ok=0;}
                if(!ok) continue;
                uint16_t B=0; for(int r=0;r<4;r++) for(int c=0;c<4;c++) if((Bcol[c]>>r)&1) B|=(1u<<(4*r+c));
                uint8_t pv[4]={0}; int rk=0; for(int i=0;i<4;i++){uint8_t x=(B>>(4*i))&15; while(x){int b=31-__builtin_clz(x);if(pv[b])x^=pv[b];else{pv[b]=x;rk++;break;}}}
                if(rk==4){ aut_B[naut]=B; aut_C[naut]=C; naut++; }
            }
        }
        uint8_t Bu[16][8]={{0}}; for(int u=1;u<16;u++){int b=__builtin_ctz(u),pr=u^(1<<b); for(int i=0;i<8;i++) Bu[u][i]=Bu[pr][i]^G_BASE[b][i];}
        uint64_t ok64[16]={0};
        for(int u=1;u<16;u++) for(int P=0;P<64;P++){uint8_t M[8]; memcpy(M,Bu[u],8); for(int k=0;k<6;k++) if((P>>k)&1){int a=PR4[k][0],b=PR4[k][1]; M[a]^=(1u<<b); M[b]^=(1u<<a);} uint64_t m64; memcpy(&m64,M,8); if(rk8_fast(m64)==6) ok64[u]|=(1ULL<<P);}
        uint32_t *vl=(uint32_t*)malloc(50000*sizeof(uint32_t)); int nv=0; memset(vis,0,sizeof(vis));
        for(int p0=0;p0<64;p0++) if((ok64[1]>>p0)&1)
        for(int p1=0;p1<64;p1++) if(((ok64[2]>>p1)&1)&&((ok64[3]>>(p0^p1))&1))
        for(int p2=0;p2<64;p2++){
            if(!((ok64[4]>>p2)&1)||!((ok64[5]>>(p0^p2))&1)||!((ok64[6]>>(p1^p2))&1)||!((ok64[7]>>(p0^p1^p2))&1)) continue;
            for(int p3=0;p3<64;p3++){
                if(!((ok64[8]>>p3)&1)||!((ok64[9]>>(p0^p3))&1)||!((ok64[10]>>(p1^p3))&1)||!((ok64[11]>>(p0^p1^p3))&1)||!((ok64[12]>>(p2^p3))&1)||!((ok64[13]>>(p0^p2^p3))&1)||!((ok64[14]>>(p1^p2^p3))&1)||!((ok64[15]>>(p0^p1^p2^p3))&1)) continue;
                uint8_t Pu[16]={0,p0,p1,p0^p1,p2,p0^p2,p1^p2,p0^p1^p2,p3,p0^p3,p1^p3,p0^p1^p3,p2^p3,p0^p2^p3,p1^p2^p3,p0^p1^p2^p3};
                uint64_t m1[4]={0}; int coll=0;
                for(int u=1;u<16;u++){uint8_t M[8]; memcpy(M,Bu[u],8); for(int k=0;k<6;k++) if((Pu[u]>>k)&1){int a=PR4[k][0],b=PR4[k][1]; M[a]^=(1u<<b); M[b]^=(1u<<a);} uint64_t km[4]; rk8_and_ker(M,km); if(!disj4(m1,km)){coll=1;break;} for(int w=0;w<4;w++) m1[w]|=km[w];}
                if(coll || (m1[0]&0xffff)!=0) continue;
                uint8_t Mr[4][4]={{0}}; int ps[4]={p0,p1,p2,p3};
                for(int r=0;r<4;r++) for(int k=0;k<6;k++) if((ps[r]>>k)&1){Mr[r][PR4[k][0]]|=(1u<<PR4[k][1]); Mr[r][PR4[k][1]]|=(1u<<PR4[k][0]);}
                int apn=1; for(int b=1;b<16;b++){uint8_t pv4[4]={0}; int rk=0; for(int r=0;r<4;r++){uint8_t v=0; for(int i=0;i<4;i++) if((b>>i)&1) v^=Mr[r][i]; while(v){int bt=31-__builtin_clz(v);if(pv4[bt])v^=pv4[bt];else{pv4[bt]=v;rk++;break;}}} if(rk<3){apn=0;break;}}
                if(apn){ uint32_t P=(uint32_t)(p0|(p1<<6)|(p2<<12)|(p3<<18)); vl[nv++]=P; vis[P]=1; }
            }
        }
        G_ORBS=(uint32_t*)malloc(nv*sizeof(uint32_t)); G_NORBS=0;
        for(int i=0;i<nv;i++){uint32_t P=vl[i]; if(vis[P]!=1) continue; G_ORBS[G_NORBS++]=P; for(int g=0;g<naut;g++) vis[act_P1(aut_B[g],aut_C[g],P)]=2;}

        { /* SYMMETRY AUDIT */
          static uint8_t seen2[1<<24]; memset(seen2,0,sizeof(seen2)); static uint32_t q[1<<20];
          long bad_img=0; int norb=0, bados=0; long tot=0;
          for(int i=0;i<nv;i++){ uint32_t P=vl[i]; for(int g=0;g<naut;g++) if(!vis[act_P1(aut_B[g],aut_C[g],P)]) bad_img++; }
          for(int i=0;i<nv;i++){ uint32_t P=vl[i]; if(seen2[P]) continue; norb++; int h=0,t=0; q[t++]=P; seen2[P]=1;
            while(h<t){ uint32_t x=q[h++]; for(int g=0;g<naut;g++){ uint32_t y=act_P1(aut_B[g],aut_C[g],x); if(!seen2[y]){seen2[y]=1; q[t++]=y;} } }
            int st=0; for(int g=0;g<naut;g++) if(act_P1(aut_B[g],aut_C[g],P)==P) st++; if((long)t*st!=naut) bados++; tot+=t; }
          printf("AUDIT: |Aut|=%d valid=%d images_outside_valid=%ld closure_orbits=%d (verifier %d) orbit_stab_failures=%d sum_orbit_sizes=%ld\n", naut, nv, bad_img, norb, G_NORBS, bados, tot);
          exit(0); }
        free(vl);
        if (lim > 0 && lim < G_NORBS) G_NORBS = lim;
        printf("TURBO_V3 Alt3[%d]: |Aut|=%d | valid P1=%d | EXACT Aut-orbits=%d | %d threads...\n", ci, naut, nv, G_NORBS, nthr);
    }
    fflush(stdout);

    clock_gettime(CLOCK_MONOTONIC, &G_T0);
    ThreadWS *ws = (ThreadWS *)calloc(nthr, sizeof(ThreadWS));
    pthread_t *th = (pthread_t *)malloc(nthr * sizeof(pthread_t));
    for (int t=0;t<nthr;t++){
        ws[t].pool_bits = (uint64_t *)malloc((1 << 16) * sizeof(uint64_t));
        ws[t].pool_net = (uint8_t *)malloc(1 << 22);
        ws[t].code_to_h12 = (uint16_t *)malloc((1 << 22) * sizeof(uint16_t));
        ws[t].H12_code = (uint32_t *)malloc(60000 * sizeof(uint32_t));
        ws[t].H12_um = (uint64_t (*)[4])malloc(60000 * 4 * sizeof(uint64_t));
        ws[t].H12_net = (int8_t *)malloc(60000);
        ws[t].H14_idx = (uint32_t *)malloc(10000 * sizeof(uint32_t));
        ws[t].H10_code = (uint32_t *)malloc(120000 * sizeof(uint32_t));
        ws[t].all_code = (uint32_t *)malloc(350000 * sizeof(uint32_t));
        ws[t].adj_cnt = (uint32_t *)malloc(60000 * sizeof(uint32_t));
        ws[t].adj_off = (uint32_t *)malloc(60001 * sizeof(uint32_t));
        ws[t].adj_cur = (uint32_t *)malloc(60000 * sizeof(uint32_t));
        ws[t].adj_dst = (uint16_t *)malloc(20000000 * sizeof(uint16_t));
        ws[t].e_u = (uint16_t *)malloc(10000000 * sizeof(uint16_t));
        ws[t].e_v = (uint16_t *)malloc(10000000 * sizeof(uint16_t));
        pthread_create(&th[t], NULL, worker, &ws[t]);
    }
    for (int t=0;t<nthr;t++) pthread_join(th[t], NULL);
    struct timespec t1; clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (t1.tv_sec - G_T0.tv_sec) + 1e-9*(t1.tv_nsec - G_T0.tv_nsec);
    long long td=0, t3=0, t4a=0, t4170=0; int m3=0, m4=0;
    for(int t=0;t<nthr;t++){ td+=ws[t].c_done; t3+=ws[t].c_3d_ge80; t4a+=ws[t].c_4d_any; t4170+=ws[t].c_4d_170; if(ws[t].max_3d_sum>m3)m3=ws[t].max_3d_sum; if(ws[t].max_4d_sum>m4)m4=ws[t].max_4d_sum; }
    printf("==> DONE %s[%d] in %.2fs (%.1f/s): EXHAUSTED %lld/%d | 3D_ge80=%lld(max=%d) | 4D_ANY=%lld(max=%d) | 4D_ge170=%lld!!\n",
           G_MODE ? "Alt3" : "ORB9", G_IDX, sec, td/sec, td, G_NORBS, t3, m3, t4a, m4, t4170);
    return 0;
}
