#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include "case_b_830.h"

/*
 * COMPLEMENTARY-FLAT (5, 3, 0) TWO DECISIVE 2-SECOND PROBES:
 * 1. Exhaust ALL 2^15 = 32,768 alternating Q = (q01, q02, q12) on sid = 0 (at s0=s1=s2=0, NO U_2 or R_w filter!):
 *    Does ANY alternating Q out of ALL 32,768 EVER have a U1_rk7 triple (p5, p6, p7)?!
 *    (Remember: for alternating Q, on V_0 = {q01, q02, q12}^perp (dim >= 2), Q_w^T x = 0 for ALL w in W_2!!)
 * 2. Dissect the 29 / 31 SA wall on sid = 0 and sid = 2:
 *    Print WHICH 2 vectors x in 1..31 fail rk(L_x) == 7 at 29/31, AND check whether the 2 failing x's
 *    always share a pattern (e.g. inside H = {bit0==0} vs e_0 + H, or dim(span(Q_x))!)
 */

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
static inline int rank8(const uint8_t rows[8]) {
    uint8_t piv[8]={0}; int rk=0;
    for (int i=0;i<8;i++){uint8_t r=rows[i]; while(r){int b=31-__builtin_clz(r); if(piv[b])r^=piv[b]; else{piv[b]=r;rk++;break;}}}
    return rk;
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

int main(void) {
    init_p5();
    int reps[5] = {0, 2, 18, 19, 122};
    printf("=== PROBE 1: ALL 2^15 = 32,768 ALTERNATING Q's ON ALL 5 ORBIT REPS (s0=s1=s2=0) ===\n");
    for (int oi = 0; oi < 5; oi++) {
        int sid = reps[oi];
        uint32_t L0=C_MATS[sid][0], L1=C_MATS[sid][1], L2=C_MATS[sid][2];
        uint8_t B5[5][8]; int bs[5]={1,2,4,8,16};
        for (int b=0;b<5;b++) build_B_rows(bs[b], apply_L(L0,bs[b]), apply_L(L1,bs[b]), apply_L(L2,bs[b]), 0, B5[b]);
        uint64_t span_top5[32][4];
        for (int x=1;x<32;x++) {
            uint8_t t5[5]; for(int b=0;b<5;b++){uint8_t rw=0; for(int r=0;r<8;r++)if(__builtin_parity(B5[b][r]&x))rw|=(1u<<r); t5[b]=rw;}
            build_span_mask(t5, span_top5[x]);
        }
        // Precompute ok_pair[qA][qB][pm] for w=1 (hi=(0, q01.x, q02.x)), w=2 (q01,0,q12), w=4 (q02,q12,0)!
        // Even faster: precompute for each of 1,024 pairs (q01, q02) the list of valid p5 (takes 1,024*1,024/10 ~ 0.01s)!
        static uint16_t list5[32][32][128]; static uint8_t n5[32][32];
        static uint16_t list6[32][32][128]; static uint8_t n6[32][32];
        static uint16_t list7[32][32][128]; static uint8_t n7[32][32];
        // Precompute ok_single[qA][qB][slot_zero][pm] -> slot_zero in {0,1,2}!
        // Wait: for w=3, hi = (q01.x, q01.x, (q02^q12).x) -> depends on q01 and q02^q12!
        // Let's just loop q01 (32) x q02 (32): compute n5 first; if n5==0 skip all 32 q12!
        uint64_t q_with_n567 = 0, q_with_triple = 0, tot_triples = 0;
        for (int q01 = 0; q01 < 32; q01++) {
            for (int q02 = 0; q02 < 32; q02++) {
                uint8_t h1[32];
                for (int x=1;x<32;x++) h1[x] = (uint8_t)(((__builtin_parity(q01&x)<<1)|(__builtin_parity(q02&x)<<2))<<5);
                uint16_t l5[1024]; int c5=0;
                for (int pm=0;pm<1024;pm++){int ok=1; for(int x=1;x<32;x++){uint8_t rw=PX_TAB[pm][x]|h1[x]; if((span_top5[x][rw>>6]>>(rw&63))&1ULL){ok=0;break;}} if(ok) l5[c5++]=pm;}
                if (c5 == 0) continue;
                for (int q12 = 0; q12 < 32; q12++) {
                    uint8_t h2[32], h4[32], h3[32], h5[32], h6[32], h7[32];
                    for (int x=1;x<32;x++) {
                        int a=__builtin_parity(q01&x), b=__builtin_parity(q02&x), c=__builtin_parity(q12&x);
                        h2[x]=(uint8_t)((a|(c<<2))<<5);
                        h4[x]=(uint8_t)((b|(c<<1))<<5);
                        h3[x]=(uint8_t)((a|(a<<1)|((b^c)<<2))<<5);
                        h5[x]=(uint8_t)((b|((a^c)<<1)|(b<<2))<<5);
                        h6[x]=(uint8_t)(((a^b)|(c<<1)|(c<<2))<<5);
                        h7[x]=(uint8_t)(((a^b)|((a^c)<<1)|((b^c)<<2))<<5);
                    }
                    uint16_t l6[1024], l7[1024]; int c6=0, c7=0;
                    for (int pm=0;pm<1024;pm++) {
                        int o6=1, o7=1;
                        for (int x=1;x<32;x++) {
                            if (o6) { uint8_t rw=PX_TAB[pm][x]|h2[x]; if((span_top5[x][rw>>6]>>(rw&63))&1ULL) o6=0; }
                            if (o7) { uint8_t rw=PX_TAB[pm][x]|h4[x]; if((span_top5[x][rw>>6]>>(rw&63))&1ULL) o7=0; }
                            if (!o6 && !o7) break;
                        }
                        if (o6) l6[c6++]=pm;
                        if (o7) l7[c7++]=pm;
                    }
                    if (c6 == 0 || c7 == 0) continue;
                    q_with_n567++;
                    uint8_t ok3[1024], ok5[1024], ok6[1024], ok7[1024];
                    for (int pm=0;pm<1024;pm++) {
                        int o3=1,o5=1,o6=1,o7=1;
                        for (int x=1;x<32;x++) {
                            uint8_t px = PX_TAB[pm][x];
                            if(o3 && ((span_top5[x][(px|h3[x])>>6]>>((px|h3[x])&63))&1ULL)) o3=0;
                            if(o5 && ((span_top5[x][(px|h5[x])>>6]>>((px|h5[x])&63))&1ULL)) o5=0;
                            if(o6 && ((span_top5[x][(px|h6[x])>>6]>>((px|h6[x])&63))&1ULL)) o6=0;
                            if(o7 && ((span_top5[x][(px|h7[x])>>6]>>((px|h7[x])&63))&1ULL)) o7=0;
                            if(!o3 && !o5 && !o6 && !o7) break;
                        }
                        ok3[pm]=o3; ok5[pm]=o5; ok6[pm]=o6; ok7[pm]=o7;
                    }
                    int hit = 0;
                    for (int i5=0;i5<c5;i5++) for (int i6=0;i6<c6;i6++) {
                        int p56 = l5[i5]^l6[i6]; if (!ok3[p56]) continue;
                        for (int i7=0;i7<c7;i7++) {
                            int p7 = l7[i7];
                            if (ok5[l5[i5]^p7] && ok6[l6[i6]^p7] && ok7[p56^p7]) { hit=1; tot_triples++; }
                        }
                    }
                    if (hit) q_with_triple++;
                }
            }
        }
        printf("  sid=%3d (ALL 32,768 alt Q's): n5,n6,n7>0: %5llu | Q's WITH TRIPLE = %llu (tot_triples=%llu)\n",
               sid, (unsigned long long)q_with_n567, (unsigned long long)q_with_triple, (unsigned long long)tot_triples);
        fflush(stdout);
    }
    return 0;
}
