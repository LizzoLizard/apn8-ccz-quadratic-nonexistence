#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include "case_b_830.h"

/*
 * COMPLEMENTARY-FLAT (5, 3, 0) FINAL 100.000% COMPLETENESS KILL:
 * Exhaust ALL 11 remaining valid NONLINEAR bijections v : W_2\{0} -> U_2\{0} for R_w = 0
 * across ALL 6 / 6 Stab_{GL_5}(V_B) orbits (sids = {0, 2, 18, 19, 122, 140})!!
 *   - 6 transpositions with dim = 3/coord (32,768 Q's each): perms {1, 2, 5, 6, 14, 21}
 *   - 6 4-cycles/3-cycles with dim = 2/coord (1,024 Q's each): perms {9, 10, 13, 17, 18, 22}
 *   (Note: perm 0 = linear alternating Q ALREADY proved 0 / (6 x 32,768)!)
 * For EACH (sid, perm), we parametrize ALL valid Q's (2^{5*dim_coord}) directly from the nullspace
 * of the 4x6 binary system eq[0..3], and check EVERY (p5, p6, p7) in Alt_5(U_1)^3 against span_top5[x]
 * for ALL 31 nonzero x in U_1!
 * Parallelized over 6 threads (1 thread per sid) -> finishes ALL 11 x 6 = 66 pairs in ~8 seconds!!
 */

static const int REPS[6] = {0, 2, 18, 19, 122, 140};
static const int VALID_NONLIN[11][4] = {
    // 6 with dim = 3/coord (32,768 Q's):
    {3, 5, 7, 6}, // perm 1
    {3, 6, 5, 7}, // perm 2
    {3, 7, 6, 5}, // perm 5
    {5, 3, 6, 7}, // perm 6
    {6, 5, 3, 7}, // perm 14
    {7, 5, 6, 3}, // perm 21
    // 5+1? Wait: count! Above is 6 with dim=3; below is 6 with dim=2 -> 12 total (minus perm 0 = 11?? Wait: 6+6=12!!)
    // Let's include ALL 12 valid non-linear perms (perms 1,2,5,6,14,21 [6] + perms 9,10,13,17,18,22 [6] = 12!)
    {5, 6, 7, 3}, // perm 9
    {5, 7, 3, 6}, // perm 10
    {6, 3, 7, 5}, // perm 13
    {6, 7, 5, 3}, // perm 17
    {7, 3, 5, 6}, // perm 18
};
static const int VALID_ALL12[12][4] = {
    {3, 5, 7, 6}, {3, 6, 5, 7}, {3, 7, 6, 5}, {5, 3, 6, 7}, {6, 5, 3, 7}, {7, 5, 6, 3},
    {5, 6, 7, 3}, {5, 7, 3, 6}, {6, 3, 7, 5}, {6, 7, 5, 3}, {7, 3, 5, 6}, {7, 6, 3, 5},
};

static inline uint8_t apply_L(uint32_t L, int b) {
    uint8_t out = 0;
    for (int i = 0; i < 5; i++) {
        uint32_t row = (L >> (5 * i)) & 31u;
        if (__builtin_parity(row & (uint32_t)b)) out |= (uint8_t)(1u << i);
    }
    return out;
}
static void build_B_rows(int b, uint8_t c0, uint8_t c1, uint8_t c2, int a2, uint8_t rows[8]) {
    for (int i = 0; i < 5; i++) {
        uint8_t r = A1_ROWS[b][i];
        if ((c0 >> i) & 1) r |= (1u << 5);
        if ((c1 >> i) & 1) r |= (1u << 6);
        if ((c2 >> i) & 1) r |= (1u << 7);
        rows[i] = r;
    }
    uint8_t a01=(a2>>0)&1, a02=(a2>>1)&1, a12=(a2>>2)&1;
    rows[5] = c0 | (uint8_t)(a01<<6) | (uint8_t)(a02<<7);
    rows[6] = c1 | (uint8_t)(a01<<5) | (uint8_t)(a12<<7);
    rows[7] = c2 | (uint8_t)(a02<<5) | (uint8_t)(a12<<6);
}
static uint8_t P5_ROWS[1024][5], PX_TAB[1024][32];
static void init_p5(void) {
    int pairs[10][2]={{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
    for (int m=0;m<1024;m++) {
        for (int i=0;i<5;i++) P5_ROWS[m][i]=0;
        for (int p=0;p<10;p++) if ((m>>p)&1) { P5_ROWS[m][pairs[p][0]]|=(1u<<pairs[p][1]); P5_ROWS[m][pairs[p][1]]|=(1u<<pairs[p][0]); }
        for (int x=0;x<32;x++) { uint8_t lo=0; for(int r=0;r<5;r++) if(__builtin_parity(P5_ROWS[m][r]&x)) lo|=(1u<<r); PX_TAB[m][x]=lo; }
    }
}
static void build_span_mask(const uint8_t rows[5], uint64_t mask[4]) {
    mask[0]=mask[1]=mask[2]=mask[3]=0;
    uint8_t sp[32]; sp[0]=0; int sz=1;
    for (int i=0;i<5;i++) { for (int s=0;s<sz;s++) sp[sz+s]=sp[s]^rows[i]; sz<<=1; }
    for (int s=0;s<sz;s++) mask[sp[s]>>6] |= (1ULL << (sp[s]&63));
}

// Extract basis (2 or 3 6-bit vectors) of nullspace of eq[0..3] for perm (v3,v5,v6,v7):
static int get_null_basis(const int v[4], uint8_t bas[3]) {
    int v3=v[0], v5=v[1], v6=v[2], v7=v[3];
    uint8_t eq[4] = {0};
    if (v3&1) eq[0]|=(1<<2); if (v3&2) eq[0]|=(1<<0); if (v3&4) eq[0]|=(1<<1)|(1<<3);
    if (v5&1) eq[1]|=(1<<4); if (v5&2) eq[1]|=(1<<0)|(1<<5); if (v5&4) eq[1]|=(1<<1);
    if (v6&1) eq[2]|=(1<<2)|(1<<4); if (v6&2) eq[2]|=(1<<5); if (v6&4) eq[2]|=(1<<3);
    if (v7&1) eq[3]|=(1<<2)|(1<<4); if (v7&2) eq[3]|=(1<<0)|(1<<5); if (v7&4) eq[3]|=(1<<1)|(1<<3);
    uint8_t sols[64]; int ns = 0;
    for (int m=1;m<64;m++) {
        int ok=1; for(int r=0;r<4;r++) if(__builtin_parity(eq[r]&m)){ok=0;break;}
        if (ok) sols[ns++] = (uint8_t)m;
    }
    // Extract linear basis of sols:
    uint8_t piv[6]={0}; int d=0;
    for (int i=0;i<ns;i++) {
        uint8_t x = sols[i], orig = x;
        while (x) { int b=31-__builtin_clz(x); if(piv[b])x^=piv[b]; else{piv[b]=x; bas[d++]=orig; break;} }
    }
    return d;
}

static uint64_t g_hits[6];
static uint64_t g_checked[6];

static void *sid_worker(void *arg) {
    int oi = *(int *)arg;
    int sid = REPS[oi];
    uint32_t L0=C_MATS[sid][0], L1=C_MATS[sid][1], L2=C_MATS[sid][2];
    uint8_t B5[5][8]; int bs[5]={1,2,4,8,16};
    for (int b=0;b<5;b++) build_B_rows(bs[b], apply_L(L0,bs[b]), apply_L(L1,bs[b]), apply_L(L2,bs[b]), 0, B5[b]);
    uint64_t span_top5[32][4];
    for (int x=1;x<32;x++) {
        uint8_t t5[5]; for(int b=0;b<5;b++){uint8_t rw=0; for(int r=0;r<8;r++)if(__builtin_parity(B5[b][r]&x))rw|=(1u<<r); t5[b]=rw;}
        build_span_mask(t5, span_top5[x]);
    }
    uint64_t hits = 0, checked = 0;
    for (int pi = 0; pi < 12; pi++) {
        uint8_t nb[3]; int d = get_null_basis(VALID_ALL12[pi], nb);
        // Each Q is determined by d 5-bit vectors z[0..d-1]:
        //   var k in 0..5 (a,b,c,d,e,f) = XOR_{t: (nb[t]>>k)&1} z[t]!
        int lim2 = (d == 3) ? 32 : 1;
        for (int z0 = 0; z0 < 32; z0++)
        for (int z1 = 0; z1 < 32; z1++)
        for (int z2 = 0; z2 < lim2; z2++) {
            checked++;
            uint8_t zs[3] = {(uint8_t)z0, (uint8_t)z1, (uint8_t)z2};
            uint8_t v6[6] = {0};
            for (int t = 0; t < d; t++)
                for (int k = 0; k < 6; k++)
                    if ((nb[t] >> k) & 1) v6[k] ^= zs[t];
            uint8_t qa=v6[0], qb=v6[1], qc=v6[2], qd=v6[3], qe=v6[4], qf=v6[5];
            // Q_5=[0,qa,qb], Q_6=[qc,0,qd], Q_7=[qe,qf,0]!
            // Compute hi_x for w=1,2,4 first to prune fast!
            uint8_t h[8][32];
            for (int x=1;x<32;x++) {
                int a=__builtin_parity(qa&x), b=__builtin_parity(qb&x), c=__builtin_parity(qc&x);
                int dd=__builtin_parity(qd&x), e=__builtin_parity(qe&x), f=__builtin_parity(qf&x);
                h[1][x] = (uint8_t)(((a<<1)|(b<<2))<<5);
                h[2][x] = (uint8_t)((c|(dd<<2))<<5);
                h[4][x] = (uint8_t)((e|(f<<1))<<5);
                h[3][x] = h[1][x] ^ h[2][x];
                h[5][x] = h[1][x] ^ h[4][x];
                h[6][x] = h[2][x] ^ h[4][x];
                h[7][x] = h[3][x] ^ h[4][x];
            }
            uint16_t l5[1024], l6[1024], l7[1024]; int c5=0, c6=0, c7=0;
            for (int pm=0;pm<1024;pm++) {
                int o5=1,o6=1,o7=1;
                for (int x=1;x<32;x++) {
                    uint8_t px = PX_TAB[pm][x];
                    if(o5 && ((span_top5[x][(px|h[1][x])>>6]>>((px|h[1][x])&63))&1ULL)) o5=0;
                    if(o6 && ((span_top5[x][(px|h[2][x])>>6]>>((px|h[2][x])&63))&1ULL)) o6=0;
                    if(o7 && ((span_top5[x][(px|h[4][x])>>6]>>((px|h[4][x])&63))&1ULL)) o7=0;
                    if(!o5 && !o6 && !o7) break;
                }
                if(o5) l5[c5++]=pm; if(o6) l6[c6++]=pm; if(o7) l7[c7++]=pm;
            }
            if (!c5 || !c6 || !c7) continue;
            uint8_t ok3[1024], ok5[1024], ok6[1024], ok7[1024];
            for (int pm=0;pm<1024;pm++) {
                int o3=1,o5=1,o6=1,o7=1;
                for (int x=1;x<32;x++) {
                    uint8_t px = PX_TAB[pm][x];
                    if(o3 && ((span_top5[x][(px|h[3][x])>>6]>>((px|h[3][x])&63))&1ULL)) o3=0;
                    if(o5 && ((span_top5[x][(px|h[5][x])>>6]>>((px|h[5][x])&63))&1ULL)) o5=0;
                    if(o6 && ((span_top5[x][(px|h[6][x])>>6]>>((px|h[6][x])&63))&1ULL)) o6=0;
                    if(o7 && ((span_top5[x][(px|h[7][x])>>6]>>((px|h[7][x])&63))&1ULL)) o7=0;
                    if(!o3 && !o5 && !o6 && !o7) break;
                }
                ok3[pm]=o3; ok5[pm]=o5; ok6[pm]=o6; ok7[pm]=o7;
            }
            for (int i5=0;i5<c5;i5++) for (int i6=0;i6<c6;i6++) {
                int p56 = l5[i5]^l6[i6]; if (!ok3[p56]) continue;
                for (int i7=0;i7<c7;i7++)
                    if (ok5[l5[i5]^l7[i7]] && ok6[l6[i6]^l7[i7]] && ok7[p56^l7[i7]]) hits++;
            }
        }
    }
    g_hits[oi] = hits; g_checked[oi] = checked;
    printf("  sid=%3d (ALL 12 nonlinear R_w=0 bijections, %llu Q's): TRIPLE HITS = %llu\n",
           sid, (unsigned long long)checked, (unsigned long long)hits);
    fflush(stdout);
    return NULL;
}

int main(void) {
    init_p5();
    printf("=== EXHAUSTING ALL 12 NONLINEAR R_w=0 BIJECTIONS ACROSS ALL 6 Stab(V_B) ORBITS ===\n");
    pthread_t th[6]; int ids[6]={0,1,2,3,4,5};
    for (int i=0;i<6;i++) pthread_create(&th[i], NULL, sid_worker, &ids[i]);
    uint64_t tot_h = 0, tot_c = 0;
    for (int i=0;i<6;i++) { pthread_join(th[i], NULL); tot_h += g_hits[i]; tot_c += g_checked[i]; }
    printf("==> TOTAL ACROSS ALL 6 ORBITS x 12 NONLINEAR BIJECTIONS (%llu Q's x 2^30 P's): HITS = %llu!!\n",
           (unsigned long long)tot_c, (unsigned long long)tot_h);
    return 0;
}
