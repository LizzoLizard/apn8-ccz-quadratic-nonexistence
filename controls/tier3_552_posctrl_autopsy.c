#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "case_b_830.h"

// POSITIVE CONTROL + AUTOPSY of tier3_552_test_apn.c!
// 1. Positive control: run test_D2 with K1_P = 0 (only W_2 self-disjointness!) -> MUST find valid W_2 blocks!
// 2. Autopsy with TRUE K1_P: count EXACTLY where every C_2 bijection dies:
//      - single-d collision (valid_a2[d] == 0 for some d in 4..31),
//      - or d=4..7 overlap, or d=8..15 overlap, or d=16..31 overlap!
//    AND check WHETHER the collision is with U_1 (31 pts) OR with K1_out (62+ pts outside U_1)!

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
    uint8_t a01 = (uint8_t)((a2 >> 0) & 1), a02 = (uint8_t)((a2 >> 1) & 1), a12 = (uint8_t)((a2 >> 2) & 1);
    rows[5] = c0 | (uint8_t)(a01 << 6) | (uint8_t)(a02 << 7);
    rows[6] = c1 | (uint8_t)(a01 << 5) | (uint8_t)(a12 << 7);
    rows[7] = c2 | (uint8_t)(a02 << 5) | (uint8_t)(a12 << 6);
}

static void compute_ker_all(const uint8_t rows_in[8], uint64_t out[4], uint8_t *out_u1) {
    uint8_t piv[8] = {0};
    for (int i = 0; i < 8; i++) {
        uint8_t r = rows_in[i];
        while (r) {
            int bit = 31 - __builtin_clz((unsigned)r);
            if (piv[bit]) r ^= piv[bit];
            else { piv[bit] = r; break; }
        }
    }
    for (int bit = 0; bit < 8; bit++) {
        if (!piv[bit]) continue;
        for (int b2 = bit + 1; b2 < 8; b2++)
            if (piv[b2] && ((piv[b2] >> bit) & 1)) piv[b2] ^= piv[bit];
    }
    uint8_t kbas[8]; int kdim = 0;
    for (int f = 0; f < 8; f++) {
        if (piv[f]) continue;
        uint8_t v = (uint8_t)(1u << f);
        for (int p = 0; p < 8; p++) if (piv[p] && ((piv[p] >> f) & 1)) v |= (uint8_t)(1u << p);
        kbas[kdim++] = v;
    }
    out[0] = out[1] = out[2] = out[3] = 0; if (out_u1) *out_u1 = 0;
    uint8_t span[256]; span[0] = 0; int sz = 1;
    for (int i = 0; i < kdim; i++) {
        for (int s = 0; s < sz; s++) span[sz + s] = (uint8_t)(span[s] ^ kbas[i]);
        sz <<= 1;
    }
    for (int s = 1; s < sz; s++) {
        uint8_t v = span[s];
        if (out_u1 && v < 32) *out_u1 = v;
        if (!out_u1 || v >= 32) out[v >> 6] |= (1ULL << (v & 63));
    }
}

static const int PAIR_I[10] = {0,0,0,0,1,1,1,2,2,3};
static const int PAIR_J[10] = {1,2,3,4,2,3,4,3,4,4};
static int PAIR_IDX[5][5];

static uint16_t wedge5(int u, int v) {
    uint16_t code = 0;
    for (int p = 0; p < 10; p++) {
        int i = PAIR_I[p], j = PAIR_J[p];
        int val = (((u >> i) & 1) & ((v >> j) & 1)) ^ (((u >> j) & 1) & ((v >> i) & 1));
        if (val) code |= (uint16_t)(1u << p);
    }
    return code;
}

static void code5_to_rows(uint16_t c, uint8_t m[5]) {
    memset(m, 0, 5);
    for (int p = 0; p < 10; p++) if ((c >> p) & 1) {
        m[PAIR_I[p]] |= (1u << PAIR_J[p]);
        m[PAIR_J[p]] |= (1u << PAIR_I[p]);
    }
}

static int code5_rank_and_ker(uint16_t c, uint8_t *ker1, uint8_t ker_pts[7]) {
    uint8_t m[5]; code5_to_rows(c, m);
    uint8_t piv[5] = {0}; int rk = 0;
    for (int i = 0; i < 5; i++) {
        uint8_t r = m[i];
        while (r) {
            int bit = 31 - __builtin_clz((unsigned)r);
            if (piv[bit]) r ^= piv[bit];
            else { piv[bit] = r; rk++; break; }
        }
    }
    if (ker1 || ker_pts) {
        for (int bit = 0; bit < 5; bit++) if (piv[bit])
            for (int b2 = bit + 1; b2 < 5; b2++) if (piv[b2] && ((piv[b2] >> bit) & 1)) piv[b2] ^= piv[bit];
        uint8_t kb[5]; int kd = 0;
        for (int f = 0; f < 5; f++) {
            if (piv[f]) continue;
            uint8_t v = (uint8_t)(1u << f);
            for (int p = 0; p < 5; p++) if (piv[p] && ((piv[p] >> f) & 1)) v |= (uint8_t)(1u << p);
            kb[kd++] = v;
        }
        if (rk == 4 && ker1) *ker1 = kb[0];
        if (rk == 2 && ker_pts) {
            ker_pts[0] = kb[0]; ker_pts[1] = kb[1]; ker_pts[2] = kb[0] ^ kb[1];
            ker_pts[3] = kb[2]; ker_pts[4] = kb[0] ^ kb[2]; ker_pts[5] = kb[1] ^ kb[2];
            ker_pts[6] = kb[0] ^ kb[1] ^ kb[2];
        }
    }
    return rk;
}

typedef struct { uint16_t basis[5]; uint64_t mask[16]; } CaseB5;
static CaseB5 ALL_VB[868];
static int N_VB = 0;

static void build_all_vb(void) {
    for (int p = 0; p < 10; p++) PAIR_IDX[PAIR_I[p]][PAIR_J[p]] = p;
    for (int e0 = 1; e0 < 32; e0++) {
        uint16_t sbas[4]; int ns = 0;
        uint8_t in_s[1024] = {0}; in_s[0] = 1;
        for (int b = 0; b < 5; b++) {
            uint16_t w = wedge5(e0, 1 << b);
            if (!in_s[w]) {
                sbas[ns++] = w;
                uint16_t cur[16]; int nc = 0;
                for (int x = 0; x < 1024; x++) if (in_s[x]) cur[nc++] = (uint16_t)x;
                for (int i = 0; i < nc; i++) in_s[cur[i] ^ w] = 1;
            }
        }
        uint8_t seen[1024] = {0};
        for (int x = 0; x < 1024; x++) if (in_s[x]) seen[x] = 1;
        for (int m0 = 1; m0 < 1024; m0++) {
            if (seen[m0]) continue;
            int all_rk4 = 1;
            for (int x = 0; x < 1024; x++) if (in_s[x]) {
                seen[m0 ^ x] = 1;
                if (code5_rank_and_ker((uint16_t)(m0 ^ x), NULL, NULL) != 4) all_rk4 = 0;
            }
            if (all_rk4) {
                CaseB5 *vb = &ALL_VB[N_VB++];
                for (int i = 0; i < 4; i++) vb->basis[i] = sbas[i];
                vb->basis[4] = (uint16_t)m0;
                memset(vb->mask, 0, sizeof(vb->mask));
                for (int x = 0; x < 1024; x++) if (in_s[x]) {
                    vb->mask[x >> 6] |= (1ULL << (x & 63));
                    int y = x ^ m0;
                    vb->mask[y >> 6] |= (1ULL << (y & 63));
                }
            }
        }
    }
}

static uint16_t restricted_code5(const uint8_t Brows[8], const uint8_t u2[5]) {
    uint16_t code = 0;
    for (int i = 0; i < 5; i++) {
        uint8_t xi = u2[i], Bxi = 0;
        for (int r = 0; r < 8; r++) if (__builtin_parity(Brows[r] & xi)) Bxi |= (uint8_t)(1u << r);
        for (int j = i + 1; j < 5; j++) {
            if (__builtin_parity(Bxi & u2[j])) code |= (uint16_t)(1u << PAIR_IDX[i][j]);
        }
    }
    return code;
}

static void transform_B(const uint8_t Brows[8], const uint8_t P[8], uint8_t Bout[8]) {
    memset(Bout, 0, 8);
    for (int i = 0; i < 8; i++) {
        uint8_t xi = P[i], Bxi = 0;
        for (int r = 0; r < 8; r++) if (__builtin_parity(Brows[r] & xi)) Bxi |= (uint8_t)(1u << r);
        for (int j = i + 1; j < 8; j++) {
            if (__builtin_parity(Bxi & P[j])) {
                Bout[i] |= (uint8_t)(1u << j);
                Bout[j] |= (uint8_t)(1u << i);
            }
        }
    }
}

static int solve_15var(const uint16_t eq_lhs[16], const uint8_t eq_rhs[3][16],
                       uint16_t x0_out[3], uint16_t bas_out[15]) {
    uint32_t mat[16];
    for (int i = 0; i < 16; i++) {
        mat[i] = (uint32_t)eq_lhs[i]
               | ((uint32_t)eq_rhs[0][i] << 15)
               | ((uint32_t)eq_rhs[1][i] << 16)
               | ((uint32_t)eq_rhs[2][i] << 17);
    }
    int piv_row[15]; for (int c = 0; c < 15; c++) piv_row[c] = -1;
    int r = 0;
    for (int c = 0; c < 15 && r < 16; c++) {
        int f = -1;
        for (int i = r; i < 16; i++) if ((mat[i] >> c) & 1u) { f = i; break; }
        if (f < 0) continue;
        uint32_t tmp = mat[r]; mat[r] = mat[f]; mat[f] = tmp;
        for (int i = 0; i < 16; i++) if (i != r && ((mat[i] >> c) & 1u)) mat[i] ^= mat[r];
        piv_row[c] = r; r++;
    }
    for (int i = r; i < 16; i++) if ((mat[i] >> 15) & 7u) return -1;
    for (int j = 0; j < 3; j++) {
        uint16_t x0 = 0;
        for (int c = 0; c < 15; c++) if (piv_row[c] >= 0 && ((mat[piv_row[c]] >> (15 + j)) & 1u)) x0 |= (uint16_t)(1u << c);
        x0_out[j] = x0;
    }
    int ndim = 0;
    for (int fc = 0; fc < 15; fc++) {
        if (piv_row[fc] >= 0) continue;
        uint16_t v = (uint16_t)(1u << fc);
        for (int pc = 0; pc < 15; pc++) if (piv_row[pc] >= 0 && ((mat[piv_row[pc]] >> fc) & 1u)) v |= (uint16_t)(1u << pc);
        bas_out[ndim++] = v;
    }
    return ndim;
}

static int reduce_nullspace_on_rk2(int ndim, const uint16_t bas[15],
                                   const int rk2_ds[15], const uint8_t rk2_kers[15][7],
                                   uint16_t eff_bas[15], uint16_t ker_bas[15], int *nker_out) {
    uint64_t sig[15][2];
    for (int bi = 0; bi < ndim; bi++) {
        uint16_t v = bas[bi];
        uint8_t v0 = v & 31u, v1 = (v >> 5) & 31u, v2 = (v >> 10) & 31u;
        uint64_t s0 = 0, s1 = 0; int bit = 0;
        for (int i = 0; i < 15; i++) {
            int d = rk2_ds[i];
            uint8_t cd = ((d>>2)&1 ? v0 : 0) ^ ((d>>3)&1 ? v1 : 0) ^ ((d>>4)&1 ? v2 : 0);
            for (int k = 0; k < 7; k++) {
                if (__builtin_parity(cd & rk2_kers[i][k])) {
                    if (bit < 64) s0 |= (1ULL << bit); else s1 |= (1ULL << (bit - 64));
                }
                bit++;
            }
        }
        sig[bi][0] = s0; sig[bi][1] = s1;
    }
    uint64_t piv0[15], piv1[15]; uint16_t pvec[15]; int pbit[15]; int neff = 0, nker = 0;
    for (int bi = 0; bi < ndim; bi++) {
        uint64_t a0 = sig[bi][0], a1 = sig[bi][1];
        uint16_t v = bas[bi];
        for (int p = 0; p < neff; p++) {
            int b = pbit[p];
            int has = (b < 64) ? ((a0 >> b) & 1ULL) : ((a1 >> (b - 64)) & 1ULL);
            if (has) { a0 ^= piv0[p]; a1 ^= piv1[p]; v ^= pvec[p]; }
        }
        if (a0 || a1) {
            int b = a0 ? __builtin_ctzll(a0) : (64 + __builtin_ctzll(a1));
            piv0[neff] = a0; piv1[neff] = a1; pbit[neff] = b; pvec[neff] = v;
            eff_bas[neff] = bas[bi];
            neff++;
        } else {
            ker_bas[nker++] = v;
        }
    }
    *nker_out = nker;
    return neff;
}

typedef struct {
    uint64_t bijs, fail_single, fail_4, fail_8, fail_16, pass_all;
    uint64_t posctrl_self_pass;
    uint64_t pass_u1_only;
} Stats;

static void audit_D2(const uint8_t BW1_P[5][8], const uint64_t K1_P[4], const uint64_t U1_P[4],
                     const uint16_t vb_bas[5], const uint16_t cx[3], Stats *st) {
    st->bijs++;
    uint8_t Cw0[2][3];
    for (int j = 0; j < 3; j++) { Cw0[0][j] = BW1_P[0][5 + j] & 31u; Cw0[1][j] = BW1_P[1][5 + j] & 31u; }
    int dw0[2] = {0, 0};
    for (int k = 0; k < 2; k++) {
        int a01 = (BW1_P[k][5] >> 6) & 1, a02 = (BW1_P[k][5] >> 7) & 1, a12 = (BW1_P[k][6] >> 7) & 1;
        dw0[k] = a01 | (a02 << 1) | (a12 << 2);
    }
    // Also compute W_0 kernels K0_P (for self-disjointness of W_2, must not collide with W_0!)
    uint64_t K0_P[4] = {0, 0, 0, 0};
    for (int b = 1; b <= 3; b++) {
        uint8_t mb[8] = {0};
        if (b & 1) for (int r = 0; r < 8; r++) mb[r] ^= BW1_P[0][r];
        if (b & 2) for (int r = 0; r < 8; r++) mb[r] ^= BW1_P[1][r];
        uint64_t km[4]; compute_ker_all(mb, km, NULL);
        for (int q = 0; q < 4; q++) K0_P[q] |= km[q];
    }

    uint8_t A2_tab[32][5], C2_tab[32][3];
    uint64_t K2[32][8][4];
    uint8_t v_self[32] = {0}, v_u1[32] = {0}, v_k1[32] = {0};
    int any_dead_k1 = 0, any_dead_u1 = 0;
    for (int d = 4; d < 32; d++) {
        uint16_t md = 0;
        for (int k = 0; k < 5; k++) if ((d >> k) & 1) md ^= vb_bas[k];
        code5_to_rows(md, A2_tab[d]);
        for (int j = 0; j < 3; j++) {
            C2_tab[d][j] = ((d&1)?Cw0[0][j]:0) ^ (((d>>1)&1)?Cw0[1][j]:0)
                         ^ (((d>>2)&1)?(cx[j]&31u):0) ^ (((d>>3)&1)?((cx[j]>>5)&31u):0) ^ (((d>>4)&1)?((cx[j]>>10)&31u):0);
        }
        for (int a2 = 0; a2 < 8; a2++) {
            uint8_t rows[8];
            for (int i = 0; i < 5; i++) {
                uint8_t r = A2_tab[d][i];
                if ((C2_tab[d][0] >> i) & 1) r |= (1u << 5);
                if ((C2_tab[d][1] >> i) & 1) r |= (1u << 6);
                if ((C2_tab[d][2] >> i) & 1) r |= (1u << 7);
                rows[i] = r;
            }
            uint8_t a01 = a2 & 1, a02 = (a2 >> 1) & 1, a12 = (a2 >> 2) & 1;
            rows[5] = C2_tab[d][0] | (uint8_t)(a01 << 6) | (uint8_t)(a02 << 7);
            rows[6] = C2_tab[d][1] | (uint8_t)(a01 << 5) | (uint8_t)(a12 << 7);
            rows[7] = C2_tab[d][2] | (uint8_t)(a02 << 5) | (uint8_t)(a12 << 6);
            compute_ker_all(rows, K2[d][a2], NULL);
            if (!((K2[d][a2][0]&K0_P[0])|(K2[d][a2][1]&K0_P[1])|(K2[d][a2][2]&K0_P[2])|(K2[d][a2][3]&K0_P[3])))
                v_self[d] |= (uint8_t)(1u << a2);
            if (!((K2[d][a2][0]&U1_P[0])|(K2[d][a2][1]&U1_P[1])|(K2[d][a2][2]&U1_P[2])|(K2[d][a2][3]&U1_P[3])))
                v_u1[d] |= (uint8_t)(1u << a2);
            if (!((K2[d][a2][0]&K1_P[0])|(K2[d][a2][1]&K1_P[1])|(K2[d][a2][2]&K1_P[2])|(K2[d][a2][3]&K1_P[3])))
                v_k1[d] |= (uint8_t)(1u << a2);
        }
        if (!v_k1[d]) any_dead_k1 = 1;
        if (!v_u1[d]) any_dead_u1 = 1;
    }

    // POSITIVE CONTROL: W_2 self-disjointness (only avoiding K0_P, ignoring W_1\W_0!)
    for (int g0 = 0; g0 < 8; g0++) {
        uint64_t u0=K0_P[0], u1=K0_P[1], u2=K0_P[2], u3=K0_P[3]; int ok4 = 1;
        for (int s = 0; s < 4; s++) {
            int d = 4 | s, ad = g0 ^ ((s&1)?dw0[0]:0) ^ (((s>>1)&1)?dw0[1]:0);
            if (!((v_self[d] >> ad) & 1)) { ok4 = 0; break; }
            const uint64_t *km = K2[d][ad];
            if ((u0&km[0])|(u1&km[1])|(u2&km[2])|(u3&km[3])) { ok4 = 0; break; }
            u0|=km[0]; u1|=km[1]; u2|=km[2]; u3|=km[3];
        }
        if (!ok4) continue;
        for (int g1 = 0; g1 < 8; g1++) {
            uint64_t v0=u0, v1=u1, v2=u2, v3=u3; int ok8 = 1;
            for (int d = 8; d < 16; d++) {
                int ad = g1 ^ (((d>>2)&1)?g0:0) ^ ((d&1)?dw0[0]:0) ^ (((d>>1)&1)?dw0[1]:0);
                if (!((v_self[d] >> ad) & 1)) { ok8 = 0; break; }
                const uint64_t *km = K2[d][ad];
                if ((v0&km[0])|(v1&km[1])|(v2&km[2])|(v3&km[3])) { ok8 = 0; break; }
                v0|=km[0]; v1|=km[1]; v2|=km[2]; v3|=km[3];
            }
            if (!ok8) continue;
            for (int g2 = 0; g2 < 8; g2++) {
                uint64_t w0=v0, w1=v1, w2=v2, w3=v3; int ok16 = 1;
                for (int d = 16; d < 32; d++) {
                    int ad = g2 ^ (((d>>3)&1)?g1:0) ^ (((d>>2)&1)?g0:0) ^ ((d&1)?dw0[0]:0) ^ (((d>>1)&1)?dw0[1]:0);
                    if (!((v_self[d] >> ad) & 1)) { ok16 = 0; break; }
                    const uint64_t *km = K2[d][ad];
                    if ((w0&km[0])|(w1&km[1])|(w2&km[2])|(w3&km[3])) { ok16 = 0; break; }
                    w0|=km[0]; w1|=km[1]; w2|=km[2]; w3|=km[3];
                }
                if (ok16) {
                    st->posctrl_self_pass++;
                    // Check if THIS valid W_2 also avoids U1_P and K1_P!
                    if (!((w0&U1_P[0])|(w1&U1_P[1])|(w2&U1_P[2])|(w3&U1_P[3]))) st->pass_u1_only++;
                    if (!((w0&(K1_P[0]^K0_P[0]))|(w1&(K1_P[1]^K0_P[1]))|(w2&(K1_P[2]^K0_P[2]))|(w3&(K1_P[3]^K0_P[3]))))
                        st->pass_all++;
                }
            }
        }
    }
    if (any_dead_k1) st->fail_single++;
    (void)any_dead_u1;
}

int main(void) {
    build_all_vb();
    Stats s222 = {0}, s244 = {0};
    int t222 = 0, t244 = 0;

    for (int sid = 0; sid < 5 && (t222 < 5 || t244 < 5); sid++) {
        uint32_t L0 = C_MATS[sid][0], L1 = C_MATS[sid][1], L2 = C_MATS[sid][2];
        uint64_t K[32][8][4]; uint8_t Brows_tab[32][8][8]; uint8_t u1_tab[32];
        for (int b = 1; b < 32; b++) {
            uint8_t c0 = apply_L(L0, b), c1 = apply_L(L1, b), c2 = apply_L(L2, b);
            for (int a2 = 0; a2 < 8; a2++) {
                build_B_rows(b, c0, c1, c2, a2, Brows_tab[b][a2]);
                uint8_t u1v = 0; compute_ker_all(Brows_tab[b][a2], K[b][a2], &u1v);
                if (a2 == 0) u1_tab[b] = u1v;
            }
        }
        int w0_list[160][3]; int nw0 = 0;
        for (int b1 = 1; b1 < 32; b1++)
            for (int b2 = b1 + 1; b2 < 32; b2++) {
                int b3 = b1 ^ b2; if (b3 < b2) continue;
                if ((u1_tab[b1] ^ u1_tab[b2]) == u1_tab[b3]) {
                    w0_list[nw0][0]=b1; w0_list[nw0][1]=b2; w0_list[nw0][2]=b3; nw0++;
                }
            }
        if (nw0 == 0) continue;

        uint64_t u2_masks[160][512][4]; uint8_t u2_bases[160][512][5]; uint8_t u1_comp[160][3];
        for (int wi = 0; wi < nw0; wi++) {
            uint8_t ua = u1_tab[w0_list[wi][0]], ub = u1_tab[w0_list[wi][1]];
            uint8_t u0_set[4] = {0, ua, ub, (uint8_t)(ua ^ ub)};
            uint8_t reps[8]; int nr = 0;
            for (int x = 0; x < 32; x++) {
                int is_min = 1;
                for (int k = 1; k < 4; k++) if ((x ^ u0_set[k]) < x) { is_min = 0; break; }
                if (is_min) reps[nr++] = (uint8_t)x;
            }
            uint8_t span[32] = {0}; int sz = 4; span[0]=0; span[1]=ua; span[2]=ub; span[3]=(uint8_t)(ua^ub);
            int nc = 0;
            for (int x = 1; x < 32 && nc < 3; x++) {
                int in = 0; for (int s = 0; s < sz; s++) if (span[s] == x) { in = 1; break; }
                if (!in) { u1_comp[wi][nc++] = (uint8_t)x; for (int s = 0; s < sz; s++) span[sz+s] = (uint8_t)(span[s]^x); sz <<= 1; }
            }
            for (int idx = 0; idx < 512; idx++) {
                uint8_t v0 = (uint8_t)(reps[idx & 7] | 32u);
                uint8_t v1 = (uint8_t)(reps[(idx >> 3) & 7] | 64u);
                uint8_t v2 = (uint8_t)(reps[(idx >> 6) & 7] | 128u);
                u2_bases[wi][idx][0]=ua; u2_bases[wi][idx][1]=ub;
                u2_bases[wi][idx][2]=v0; u2_bases[wi][idx][3]=v1; u2_bases[wi][idx][4]=v2;
                uint64_t m[4] = {0,0,0,0};
                uint8_t vcomb[8] = {0, v0, v1, (uint8_t)(v0^v1), v2, (uint8_t)(v0^v2), (uint8_t)(v1^v2), (uint8_t)(v0^v1^v2)};
                for (int vc = 1; vc < 8; vc++)
                    for (int k = 0; k < 4; k++) { uint8_t pt = (uint8_t)(vcomb[vc] ^ u0_set[k]); m[pt >> 6] |= (1ULL << (pt & 63)); }
                for (int q = 0; q < 4; q++) u2_masks[wi][idx][q] = m[q];
            }
        }

        for (int g0 = 0; g0 < 8 && (t222 < 5 || t244 < 5); g0++)
        for (int g1 = 0; g1 < 8 && (t222 < 5 || t244 < 5); g1++) {
            int a3 = g0 ^ g1;
            uint64_t m1_0 = K[1][g0][0], m1_1 = K[1][g0][1], m1_2 = K[1][g0][2], m1_3 = K[1][g0][3];
            if ((m1_0 & K[2][g1][0]) | (m1_1 & K[2][g1][1]) | (m1_2 & K[2][g1][2]) | (m1_3 & K[2][g1][3])) continue;
            uint64_t m2_0 = m1_0 | K[2][g1][0], m2_1 = m1_1 | K[2][g1][1], m2_2 = m1_2 | K[2][g1][2], m2_3 = m1_3 | K[2][g1][3];
            if ((m2_0 & K[3][a3][0]) | (m2_1 & K[3][a3][1]) | (m2_2 & K[3][a3][2]) | (m2_3 & K[3][a3][3])) continue;
            uint64_t m3_0 = m2_0 | K[3][a3][0], m3_1 = m2_1 | K[3][a3][1], m3_2 = m2_2 | K[3][a3][2], m3_3 = m2_3 | K[3][a3][3];
            for (int g2 = 0; g2 < 8 && (t222 < 5 || t244 < 5); g2++) {
                int a5 = g2 ^ g0, a6 = g2 ^ g1, a7 = g2 ^ a3;
                uint64_t u0 = m3_0, u1 = m3_1, u2 = m3_2, u3 = m3_3;
                int ok = 1; int bs4[4]={4,5,6,7}, as4[4]={g2,a5,a6,a7};
                for (int t = 0; t < 4; t++) {
                    const uint64_t *km = K[bs4[t]][as4[t]];
                    if ((u0 & km[0]) | (u1 & km[1]) | (u2 & km[2]) | (u3 & km[3])) { ok = 0; break; }
                    u0 |= km[0]; u1 |= km[1]; u2 |= km[2]; u3 |= km[3];
                }
                if (!ok) continue;
                for (int g3 = 0; g3 < 8 && (t222 < 5 || t244 < 5); g3++) {
                    int a_arr[32]; a_arr[0]=0; a_arr[1]=g0; a_arr[2]=g1; a_arr[3]=a3;
                    a_arr[4]=g2; a_arr[5]=a5; a_arr[6]=a6; a_arr[7]=a7;
                    uint64_t v0 = u0, v1 = u1, v2 = u2, v3 = u3;
                    int ok15 = 1;
                    for (int b = 8; b < 16; b++) {
                        int ab = g3 ^ a_arr[b - 8]; a_arr[b] = ab;
                        const uint64_t *km = K[b][ab];
                        if ((v0 & km[0]) | (v1 & km[1]) | (v2 & km[2]) | (v3 & km[3])) { ok15 = 0; break; }
                        v0 |= km[0]; v1 |= km[1]; v2 |= km[2]; v3 |= km[3];
                    }
                    if (!ok15) continue;
                    for (int g4 = 0; g4 < 8 && (t222 < 5 || t244 < 5); g4++) {
                        uint64_t w0 = v0, w1 = v1, w2 = v2, w3 = v3;
                        int ok31 = 1;
                        for (int b = 16; b < 32; b++) {
                            int ab = g4 ^ a_arr[b - 16]; a_arr[b] = ab;
                            const uint64_t *km = K[b][ab];
                            if ((w0 & km[0]) | (w1 & km[1]) | (w2 & km[2]) | (w3 & km[3])) { ok31 = 0; break; }
                            w0 |= km[0]; w1 |= km[1]; w2 |= km[2]; w3 |= km[3];
                        }
                        if (!ok31) continue;
                        for (int wi = 0; wi < nw0 && (t222 < 5 || t244 < 5); wi++) {
                            int b1 = w0_list[wi][0], b2 = w0_list[wi][1], b3 = w0_list[wi][2];
                            for (int idx = 0; idx < 512 && (t222 < 5 || t244 < 5); idx++) {
                                const uint64_t *um = u2_masks[wi][idx];
                                if ((w0 & um[0]) | (w1 & um[1]) | (w2 & um[2]) | (w3 & um[3])) continue;
                                uint16_t a2w1[32];
                                for (int b = 1; b < 32; b++)
                                    a2w1[b] = restricted_code5(Brows_tab[b][a_arr[b]], u2_bases[wi][idx]);
                                uint16_t c1 = a2w1[b1], c2 = a2w1[b2];
                                uint8_t P[8];
                                for (int i = 0; i < 5; i++) P[i] = u2_bases[wi][idx][i];
                                for (int i = 0; i < 3; i++) P[5 + i] = u1_comp[wi][i];
                                int w1_bas[5] = {b1, b2, 0, 0, 0};
                                {
                                    uint8_t sp[32] = {0}; int sz = 4; sp[0]=0; sp[1]=b1; sp[2]=b2; sp[3]=b3; int k = 2;
                                    for (int b = 1; b < 32 && k < 5; b++) {
                                        int in = 0; for (int s = 0; s < sz; s++) if (sp[s] == b) { in = 1; break; }
                                        if (!in) { w1_bas[k++] = b; for (int s = 0; s < sz; s++) sp[sz+s] = sp[s]^b; sz <<= 1; }
                                    }
                                }
                                uint8_t BW1_P[5][8];
                                for (int k = 0; k < 5; k++)
                                    transform_B(Brows_tab[w1_bas[k]][a_arr[w1_bas[k]]], P, BW1_P[k]);
                                uint64_t K1_P[4] = {0, 0, 0, 0}, U1_P[4] = {0, 0, 0, 0};
                                // U_1 \ U_0 in basis P: bits 5,6,7 nonzero and bits 2,3,4 zero!
                                for (int x = 1; x < 256; x++) if ((x & 0x1C) == 0 && (x & 0xE0) != 0) U1_P[x>>6] |= (1ULL << (x&63));
                                for (int b = 1; b < 32; b++) {
                                    uint8_t mb[8] = {0};
                                    for (int k = 0; k < 5; k++) if ((b >> k) & 1) for (int r = 0; r < 8; r++) mb[r] ^= BW1_P[k][r];
                                    uint64_t km[4]; compute_ker_all(mb, km, NULL);
                                    for (int q = 0; q < 4; q++) K1_P[q] |= km[q];
                                }
                                uint8_t Cw0[2][3];
                                for (int j = 0; j < 3; j++) { Cw0[0][j] = BW1_P[0][5 + j] & 31u; Cw0[1][j] = BW1_P[1][5 + j] & 31u; }

                                for (int vi = 0; vi < N_VB && (t222 < 5 || t244 < 5); vi++) {
                                    const uint64_t *vm = ALL_VB[vi].mask;
                                    if (!((vm[c1 >> 6] >> (c1 & 63)) & 1ULL)) continue;
                                    if (!((vm[c2 >> 6] >> (c2 & 63)) & 1ULL)) continue;
                                    int clash = 0;
                                    for (int b = 1; b < 32; b++) {
                                        if (b == b1 || b == b2 || b == b3) continue;
                                        uint16_t cb = a2w1[b];
                                        if ((vm[cb >> 6] >> (cb & 63)) & 1ULL) { clash = 1; break; }
                                    }
                                    if (clash) continue;
                                    uint16_t vb_bas[5] = {c1, c2, 0, 0, 0};
                                    uint16_t sp[32]; sp[0]=0; sp[1]=c1; sp[2]=c2; sp[3]=c1^c2; int sz = 4; int nb = 2;
                                    for (int i = 0; i < 5 && nb < 5; i++) {
                                        uint16_t m = ALL_VB[vi].basis[i];
                                        int in = 0; for (int s = 0; s < sz; s++) if (sp[s] == m) { in = 1; break; }
                                        if (!in) { vb_bas[nb++] = m; for (int s = 0; s < sz; s++) sp[sz+s] = sp[s]^m; sz <<= 1; }
                                    }
                                    uint16_t eq_lhs[16]; uint8_t eq_rhs[3][16]; int neq = 0;
                                    int rk2_ds[15]; uint8_t rk2_kers[15][7]; int nrk2 = 0;
                                    uint32_t rk4_u2_mask = 0;
                                    for (int d = 1; d < 32; d++) {
                                        uint16_t md = 0;
                                        for (int k = 0; k < 5; k++) if ((d >> k) & 1) md ^= vb_bas[k];
                                        uint8_t u2d = 0;
                                        if (code5_rank_and_ker(md, &u2d, nrk2 < 15 ? rk2_kers[nrk2] : NULL) == 4) {
                                            rk4_u2_mask |= (1u << u2d);
                                            uint16_t lhs = 0;
                                            if ((d >> 2) & 1) lhs |= (uint16_t)u2d;
                                            if ((d >> 3) & 1) lhs |= (uint16_t)((uint16_t)u2d << 5);
                                            if ((d >> 4) & 1) lhs |= (uint16_t)((uint16_t)u2d << 10);
                                            eq_lhs[neq] = lhs;
                                            for (int j = 0; j < 3; j++) {
                                                uint8_t known = ((d & 1) ? Cw0[0][j] : 0) ^ (((d >> 1) & 1) ? Cw0[1][j] : 0);
                                                eq_rhs[j][neq] = (uint8_t)__builtin_parity(u2d & known);
                                            }
                                            neq++;
                                        } else rk2_ds[nrk2++] = d;
                                    }
                                    uint16_t x0[3], bas[15], eff_bas[15], ker_bas[15]; int nker = 0;
                                    int ndim = solve_15var(eq_lhs, eq_rhs, x0, bas);
                                    if (ndim < 0) continue;
                                    int neff = reduce_nullspace_on_rk2(ndim, bas, rk2_ds, rk2_kers, eff_bas, ker_bas, &nker);
                                    if (neff == 6 && t222 >= 5) continue;
                                    if (neff == 3 && t244 >= 5) continue;
                                    if (neff == 6) t222++; else if (neff == 3) t244++; else continue;

                                    int nc = 1 << neff;
                                    uint8_t km[3][64][15]; uint16_t cval[3][64];
                                    for (int j = 0; j < 3; j++) {
                                        for (int m = 0; m < nc; m++) {
                                            uint16_t cx = x0[j];
                                            for (int e = 0; e < neff; e++) if ((m >> e) & 1) cx ^= eff_bas[e];
                                            cval[j][m] = cx;
                                            uint8_t c0 = cx & 31u, c1_ = (cx >> 5) & 31u, c2_ = (cx >> 10) & 31u;
                                            for (int i = 0; i < 15; i++) {
                                                int d = rk2_ds[i];
                                                uint8_t col = ((d&1)?Cw0[0][j]:0) ^ (((d>>1)&1)?Cw0[1][j]:0)
                                                            ^ (((d>>2)&1)?c0:0) ^ (((d>>3)&1)?c1_:0) ^ (((d>>4)&1)?c2_:0);
                                                uint8_t zm = 0;
                                                for (int k = 0; k < 7; k++)
                                                    if (!__builtin_parity(col & rk2_kers[i][k])) zm |= (uint8_t)(1u << k);
                                                km[j][m][i] = zm;
                                            }
                                        }
                                    }
                                    int nk_tot = 1 << nker;
                                    for (int m0 = 0; m0 < nc; m0++)
                                    for (int m1 = 0; m1 < nc; m1++) {
                                        uint8_t z01[15]; int ok01 = 1;
                                        for (int i = 0; i < 15; i++) {
                                            uint8_t z = km[0][m0][i] & km[1][m1][i];
                                            if (!z) { ok01 = 0; break; }
                                            z01[i] = z;
                                        }
                                        if (!ok01) continue;
                                        for (int m2 = 0; m2 < nc; m2++) {
                                            uint32_t seen = rk4_u2_mask; int ok = 1;
                                            for (int i = 0; i < 15; i++) {
                                                uint8_t z = z01[i] & km[2][m2][i];
                                                if (z == 0 || (z & (z - 1)) != 0) { ok = 0; break; }
                                                uint8_t fu = rk2_kers[i][__builtin_ctz(z)];
                                                if ((seen >> fu) & 1u) { ok = 0; break; }
                                                seen |= (1u << fu);
                                            }
                                            if (!ok) continue;
                                            for (int k0 = 0; k0 < nk_tot; k0++)
                                            for (int k1 = 0; k1 < nk_tot; k1++)
                                            for (int k2 = 0; k2 < nk_tot; k2++) {
                                                uint16_t cx[3] = {cval[0][m0], cval[1][m1], cval[2][m2]};
                                                for (int e = 0; e < nker; e++) {
                                                    if ((k0 >> e) & 1) cx[0] ^= ker_bas[e];
                                                    if ((k1 >> e) & 1) cx[1] ^= ker_bas[e];
                                                    if ((k2 >> e) & 1) cx[2] ^= ker_bas[e];
                                                }
                                                audit_D2(BW1_P, K1_P, U1_P, vb_bas, cx, (neff == 6) ? &s222 : &s244);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    printf("=== POSITIVE CONTROL & AUTOPSY OF TIER-3 (5, 5, 2) D_2 KILL ===\n");
    printf("  (2,2,2) [5 4-tuples]: bijs=%llu | POSCTRL W_2 self-disj=%llu | avoids U_1=%llu | avoids K_1=%llu | single-d K_1 kill=%llu\n",
           (unsigned long long)s222.bijs, (unsigned long long)s222.posctrl_self_pass,
           (unsigned long long)s222.pass_u1_only, (unsigned long long)s222.pass_all, (unsigned long long)s222.fail_single);
    printf("  (2,4,4) [5 4-tuples]: bijs=%llu | POSCTRL W_2 self-disj=%llu | avoids U_1=%llu | avoids K_1=%llu | single-d K_1 kill=%llu\n",
           (unsigned long long)s244.bijs, (unsigned long long)s244.posctrl_self_pass,
           (unsigned long long)s244.pass_u1_only, (unsigned long long)s244.pass_all, (unsigned long long)s244.fail_single);
    return 0;
}
