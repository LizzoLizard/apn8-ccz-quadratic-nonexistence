#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "case_b_830.h"

/*
 * COMPLEMENTARY-FLAT (5, 3, 0) FINAL COMPLETENESS CHECKS:
 * 1. Check sid = 140 (the 6th Stab_{GL_5}(V_B) orbit rep in case_b_830.h) across ALL 32,768 alt Q's!
 * 2. Check ALL 24 bijections v : {1..7} -> {1..7} with v(1)=1, v(2)=2, v(4)=4 (1 linear + 23 nonlinear!)
 *    for the R_w = 0 branch:
 *      Wait: for fixed bijection v, Q_w * v(w) = 0 for all w in 1..7 is a LINEAR system on the 6 vectors
 *      (a, b, c, d, e, f) in (F_2^5)^6 (since Q_5=[0,a,b], Q_6=[c,0,d], Q_7=[e,f,0]):
 *        - w=3 (Q_5+Q_6 = [c, a, b+d]) * v(3) = 0
 *        - w=5 (Q_5+Q_7 = [e, a+f, b]) * v(5) = 0
 *        - w=6 (Q_6+Q_7 = [c+e, f, d]) * v(6) = 0
 *        - w=7 (Q_5+Q_6+Q_7 = [c+e, a+f, b+d]) * v(7) = 0
 *      Find the EXACT dimension of the solution space of (a,b,c,d,e,f) over F_2^5 for EACH of the 24 bijections!
 *      (Because each coordinate 0..4 is INDEPENDENT, just solve a 4x6 binary system over F_2 for each of the 24 bijections!)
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
    // 1. Check ALL 24 bijections v on {3, 5, 6, 7} for R_w = 0!
    // Variables: 0:a, 1:b, 2:c, 3:d, 4:e, 5:f (1 bit per coordinate of F_2^5!)
    //   Q_5=[0,a,b], Q_6=[c,0,d], Q_7=[e,f,0]
    //   w=3: [c, a, b^d] * (v0,v1,v2) = v0*c ^ v1*a ^ v2*(b^d)
    //   w=5: [e, a^f, b] * (v0,v1,v2) = v0*e ^ v1*(a^f) ^ v2*b
    //   w=6: [c^e, f, d] * (v0,v1,v2) = v0*(c^e) ^ v1*f ^ v2*d
    //   w=7: [c^e, a^f, b^d] * (v0,v1,v2) = v0*(c^e) ^ v1*(a^f) ^ v2*(b^d)
    int rem[4] = {3, 5, 6, 7};
    int perm[24][4], np = 0;
    for (int i=0;i<4;i++) for (int j=0;j<4;j++) if (j!=i)
      for (int k=0;k<4;k++) if (k!=i && k!=j)
        for (int l=0;l<4;l++) if (l!=i && l!=j && l!=k) {
            perm[np][0]=rem[i]; perm[np][1]=rem[j]; perm[np][2]=rem[k]; perm[np][3]=rem[l]; np++;
        }
    printf("=== CHECK 1: ALL 24 BIJECTIONS v : W_2\\{0} -> U_2\\{0} (R_w = 0) ===\n");
    for (int pi = 0; pi < 24; pi++) {
        int v3=perm[pi][0], v5=perm[pi][1], v6=perm[pi][2], v7=perm[pi][3];
        uint8_t eq[4] = {0};
        // eq0 (w=3): v0*c(2) ^ v1*a(0) ^ v2*(b(1)^d(3))
        if (v3&1) eq[0] |= (1<<2);
        if (v3&2) eq[0] |= (1<<0);
        if (v3&4) eq[0] |= (1<<1)|(1<<3);
        // eq1 (w=5): v0*e(4) ^ v1*(a(0)^f(5)) ^ v2*b(1)
        if (v5&1) eq[1] |= (1<<4);
        if (v5&2) eq[1] |= (1<<0)|(1<<5);
        if (v5&4) eq[1] |= (1<<1);
        // eq2 (w=6): v0*(c(2)^e(4)) ^ v1*f(5) ^ v2*d(3)
        if (v6&1) eq[2] |= (1<<2)|(1<<4);
        if (v6&2) eq[2] |= (1<<5);
        if (v6&4) eq[2] |= (1<<3);
        // eq3 (w=7): v0*(c(2)^e(4)) ^ v1*(a(0)^f(5)) ^ v2*(b(1)^d(3))
        if (v7&1) eq[3] |= (1<<2)|(1<<4);
        if (v7&2) eq[3] |= (1<<0)|(1<<5);
        if (v7&4) eq[3] |= (1<<1)|(1<<3);
        // Compute rank of eq[0..3]!
        uint8_t piv[6]={0}; int rk=0;
        for(int r=0;r<4;r++){uint8_t x=eq[r]; while(x){int b=31-__builtin_clz(x); if(piv[b])x^=piv[b]; else{piv[b]=x;rk++;break;}}}
        // Also check: for a solution (a,b,c,d,e,f), does rk(Q_w) == 2 for ALL 7 w?
        // Count how many 6-bit coordinate solutions exist, and check if ANY 5-var Q can give rk(Q_w)==2 for all 7 w!
        // Specifically: if dim_sol = 6 - rk <= 2, check if every Q_w can avoid having ker > 1D!
        // Wait: if dim_sol == 2, Q_5..Q_7 only depend on 2 vectors in F_2^5! Then Q_5=[0,a,b] has rk<=2;
        // check if the 3 columns of ALL Q_w ONLY have 1D kernel (v(w)) for some choice of 2 vectors!
        // Wait: if dim_sol == 2 (rk=4), the 6 scalars (a,b,c,d,e,f) live in a 2D space -> ANY Q_w has
        // at most 2 independent rows (on 2 vectors in F_2^5) -> check if Q_w even avoids extra kernel vectors in U_2!
        int sol_masks[64], nsol = 0;
        for (int m = 0; m < 64; m++) {
            int ok = 1; for (int r=0;r<4;r++) if (__builtin_parity(eq[r] & m)) { ok=0; break; }
            if (ok) sol_masks[nsol++] = m;
        }
        // Check for each w in 1..7 what ker(Q_w) is for the UNIVERSAL 2D/3D solution!
        // Specifically, a nonzero u in U_2 is in ker(Q_w) for ALL solutions iff u*(Q_w) == 0 on ALL basis solutions!
        int extra_ker = 0;
        int vw[8] = {0, 1, 2, v3, 4, v5, v6, v7};
        for (int w = 1; w < 8; w++) {
            for (int u = 1; u < 8; u++) {
                if (u == vw[w]) continue;
                int always0 = 1;
                for (int si = 0; si < nsol; si++) {
                    int m = sol_masks[si];
                    int a=(m>>0)&1, b=(m>>1)&1, c=(m>>2)&1, d=(m>>3)&1, e=(m>>4)&1, f=(m>>5)&1;
                    int c0 = ((w&2)?c:0) ^ ((w&4)?e:0);
                    int c1 = ((w&1)?a:0) ^ ((w&4)?f:0);
                    int c2 = ((w&1)?b:0) ^ ((w&2)?d:0);
                    int val = ((u&1)?c0:0) ^ ((u&2)?c1:0) ^ ((u&4)?c2:0);
                    if (val) { always0 = 0; break; }
                }
                if (always0) extra_ker++;
            }
        }
        printf("  perm %2d: v=(3->%d,5->%d,6->%d,7->%d) | eq_rk=%d (dim=%d/coord) | FORCED extra ker in U_2 = %d %s\n",
               pi, v3, v5, v6, v7, rk, 6-rk, extra_ker, (extra_ker == 0) ? "<-- VALID!!" : "(KILLED!)");
    }

    // 2. Check sid = 140 across ALL 32,768 alternating Q's!
    int sid = 140;
    uint32_t L0=C_MATS[sid][0], L1=C_MATS[sid][1], L2=C_MATS[sid][2];
    uint8_t B5[5][8]; int bs[5]={1,2,4,8,16};
    for (int b=0;b<5;b++) build_B_rows(bs[b], apply_L(L0,bs[b]), apply_L(L1,bs[b]), apply_L(L2,bs[b]), 0, B5[b]);
    uint64_t span_top5[32][4];
    for (int x=1;x<32;x++) {
        uint8_t t5[5]; for(int b=0;b<5;b++){uint8_t rw=0; for(int r=0;r<8;r++)if(__builtin_parity(B5[b][r]&x))rw|=(1u<<r); t5[b]=rw;}
        build_span_mask(t5, span_top5[x]);
    }
    uint64_t q_n567=0, q_trip=0;
    for (int q01=0;q01<32;q01++) for (int q02=0;q02<32;q02++) {
        uint8_t h1[32]; for(int x=1;x<32;x++) h1[x]=((__builtin_parity(q01&x)<<1)|(__builtin_parity(q02&x)<<2))<<5;
        uint16_t l5[1024]; int c5=0;
        for(int pm=0;pm<1024;pm++){int ok=1; for(int x=1;x<32;x++){uint8_t rw=PX_TAB[pm][x]|h1[x]; if((span_top5[x][rw>>6]>>(rw&63))&1ULL){ok=0;break;}} if(ok)l5[c5++]=pm;}
        if (!c5) continue;
        for (int q12=0;q12<32;q12++) {
            uint8_t h2[32],h4[32],h3[32],h5[32],h6[32],h7[32];
            for(int x=1;x<32;x++){int a=__builtin_parity(q01&x),b=__builtin_parity(q02&x),c=__builtin_parity(q12&x);
                h2[x]=(a|(c<<2))<<5; h4[x]=(b|(c<<1))<<5; h3[x]=(a|(a<<1)|((b^c)<<2))<<5;
                h5[x]=(b|((a^c)<<1)|(b<<2))<<5; h6[x]=((a^b)|(c<<1)|(c<<2))<<5; h7[x]=((a^b)|((a^c)<<1)|((b^c)<<2))<<5;}
            uint16_t l6[1024],l7[1024]; int c6=0,c7=0;
            for(int pm=0;pm<1024;pm++){int o6=1,o7=1; for(int x=1;x<32;x++){if(o6&&((span_top5[x][(PX_TAB[pm][x]|h2[x])>>6]>>((PX_TAB[pm][x]|h2[x])&63))&1ULL))o6=0; if(o7&&((span_top5[x][(PX_TAB[pm][x]|h4[x])>>6]>>((PX_TAB[pm][x]|h4[x])&63))&1ULL))o7=0; if(!o6&&!o7)break;} if(o6)l6[c6++]=pm; if(o7)l7[c7++]=pm;}
            if (!c6 || !c7) continue;
            q_n567++;
            uint8_t ok3[1024],ok5[1024],ok6[1024],ok7[1024];
            for(int pm=0;pm<1024;pm++){int o3=1,o5=1,o6=1,o7=1; for(int x=1;x<32;x++){uint8_t px=PX_TAB[pm][x];
                if(o3&&((span_top5[x][(px|h3[x])>>6]>>((px|h3[x])&63))&1ULL))o3=0;
                if(o5&&((span_top5[x][(px|h5[x])>>6]>>((px|h5[x])&63))&1ULL))o5=0;
                if(o6&&((span_top5[x][(px|h6[x])>>6]>>((px|h6[x])&63))&1ULL))o6=0;
                if(o7&&((span_top5[x][(px|h7[x])>>6]>>((px|h7[x])&63))&1ULL))o7=0;
                if(!o3&&!o5&&!o6&&!o7)break;} ok3[pm]=o3; ok5[pm]=o5; ok6[pm]=o6; ok7[pm]=o7;}
            int hit=0;
            for(int i5=0;i5<c5&&!hit;i5++) for(int i6=0;i6<c6&&!hit;i6++){int p56=l5[i5]^l6[i6]; if(!ok3[p56])continue;
                for(int i7=0;i7<c7&&!hit;i7++) if(ok5[l5[i5]^l7[i7]]&&ok6[l6[i6]^l7[i7]]&&ok7[p56^l7[i7]]) hit=1;}
            if(hit) q_trip++;
        }
    }
    printf("\n=== CHECK 2: sid=140 (6th & LAST Stab(V_B) orbit) ALL 32,768 alt Q's ===\n");
    printf("  sid=140: n5,n6,n7>0: %llu | Q's WITH TRIPLE = %llu\n", (unsigned long long)q_n567, (unsigned long long)q_trip);
    return 0;
}
