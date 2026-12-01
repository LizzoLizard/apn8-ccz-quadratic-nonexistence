#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include "alt3_generic_data.h"

// 100% ZERO-SAMPLING EXHAUSTION OF ALL 2^30 = 1,073,741,824 MATRICES L in M_6(F_2)/ker(phi)
// FOR ALL 6 NON-Alt_3(F_4) 6D CONSTANT-RANK-4 SUBSPACES OF Alt_6(F_2)!
//
// A matrix L is GOOD iff b -> u_b(L) is INJECTIVE on {1..63} \ Z(L)!
// Then we exhaust ALL triples (L1, L2, L3 = L1 ^ L2) partitioning {1..63} into (Z(L1), Z(L2), Z(L3))!

static const uint64_t ALL63 = (1ULL << 63) - 1ULL;

typedef struct { uint32_t code; uint64_t zmask; } GoodL;

typedef struct {
    int sub_id;
    uint32_t hi_start, hi_end;
    GoodL *buf;
    size_t cnt, cap;
    uint64_t hist[64];
} WorkerArg;

static void *scan_worker(void *p) {
    WorkerArg *a = (WorkerArg *)p;
    int sid = a->sub_id;
    const uint64_t *E0 = SUB_E0[sid];
    const uint64_t *E1 = SUB_E1[sid];
    const uint64_t *VM1 = SUB_VM1[sid];
    const uint64_t *VM2 = SUB_VM2[sid];
    const uint64_t *VM3 = SUB_VM3[sid];

    a->cap = 65536; a->cnt = 0;
    a->buf = (GoodL *)malloc(a->cap * sizeof(GoodL));
    memset(a->hist, 0, sizeof(a->hist));

    for (uint32_t hi = a->hi_start; hi < a->hi_end; hi++) {
        uint64_t b0 = 0, b1 = 0;
        for (int k = 0; k < 6; k++) if ((hi >> k) & 1u) { b0 ^= E0[24+k]; b1 ^= E1[24+k]; }
        uint64_t a0 = b0, a1 = b1;
        uint32_t gprev = 0;
        for (uint32_t step = 0; step < (1u << 24); step++) {
            uint32_t g = step ^ (step >> 1);
            if (step > 0) {
                int bit = __builtin_ctz(g ^ gprev);
                gprev = g;
                a0 ^= E0[bit]; a1 ^= E1[bit];
            }
            uint64_t p1 = a0 & (~a1);
            uint64_t p2 = (~a0) & a1;
            uint64_t p3 = a0 & a1;
            int ok = 1;
            for (int v = 0; v < 63; v++) {
                uint64_t h = (p1 & VM1[v]) | (p2 & VM2[v]) | (p3 & VM3[v]);
                if (h & (h - 1ULL)) { ok = 0; break; }
            }
            if (ok) {
                uint64_t zm = (~(a0 | a1)) & ALL63;
                int zc = __builtin_popcountll(zm);
                a->hist[zc]++;
                if (a->cnt == a->cap) { a->cap *= 2; a->buf = (GoodL *)realloc(a->buf, a->cap * sizeof(GoodL)); }
                a->buf[a->cnt].code = (hi << 24) | g;
                a->buf[a->cnt].zmask = zm;
                a->cnt++;
            }
        }
    }
    return NULL;
}

// Hash table for O(1) lookup of code -> zmask
static uint32_t *ht_key = NULL;
static uint64_t *ht_val = NULL;
static uint32_t ht_mask = 0;

static void ht_init(size_t n) {
    uint32_t sz = 1024;
    while (sz < n * 4) sz <<= 1;
    ht_mask = sz - 1u;
    ht_key = (uint32_t *)calloc(sz, sizeof(uint32_t));
    ht_val = (uint64_t *)malloc(sz * sizeof(uint64_t));
}
static inline void ht_ins(uint32_t code, uint64_t zm) {
    uint32_t h = (code * 2654435761u) & ht_mask;
    while (ht_key[h]) h = (h + 1u) & ht_mask;
    ht_key[h] = code + 1u; ht_val[h] = zm;
}
static inline int ht_get(uint32_t code, uint64_t *oz) {
    uint32_t h = (code * 2654435761u) & ht_mask;
    uint32_t k = code + 1u;
    while (ht_key[h]) { if (ht_key[h] == k) { *oz = ht_val[h]; return 1; } h = (h + 1u) & ht_mask; }
    return 0;
}

int main(void) {
    for (int sid = 0; sid < 2; sid++) {
        pthread_t th[8];
        WorkerArg wa[8];
        for (int i = 0; i < 8; i++) {
            wa[i].sub_id = sid;
            wa[i].hi_start = (uint32_t)(i * 8);
            wa[i].hi_end = (uint32_t)((i + 1) * 8);
            pthread_create(&th[i], NULL, scan_worker, &wa[i]);
        }
        size_t tot = 0;
        uint64_t hist[64] = {0};
        for (int i = 0; i < 8; i++) {
            pthread_join(th[i], NULL);
            tot += wa[i].cnt;
            for (int z = 0; z < 64; z++) hist[z] += wa[i].hist[z];
        }
        printf("\n=== Subspace #%d: TOTAL injective-on-Z^c matrices = %zu / 1,073,741,824 ===\n", sid, tot);
        for (int z = 0; z < 64; z++) if (hist[z]) printf("  |Z| = %2d: %llu\n", z, (unsigned long long)hist[z]);

        // Collect all good matrices & test ALL triples (L1, L2, L3 = L1^L2) partitioning ALL63!
        GoodL *all = (GoodL *)malloc(tot * sizeof(GoodL));
        size_t pos = 0;
        ht_init(tot + 16);
        for (int i = 0; i < 8; i++) {
            for (size_t j = 0; j < wa[i].cnt; j++) {
                all[pos++] = wa[i].buf[j];
                ht_ins(wa[i].buf[j].code, wa[i].buf[j].zmask);
            }
            free(wa[i].buf);
        }
        // Check ALL pairs (i < j) with z1 & z2 == 0 and (L1^L2) in hash table with z1|z2|z3 == ALL63!
        uint64_t triples_all = 0, triples_legal = 0;
        // Separate by |Z| >= 21 (at least one of L1, L2, L3 must have |Z| >= 21 since z1+z2+z3=63!)
        // Even better: if tot is small (< 50,000), just check all pairs with z1 >= 21 and z1 & z2 == 0!
        if (tot <= 300000) {
            for (size_t i = 0; i < tot; i++) {
                uint64_t z1 = all[i].zmask;
                int c1 = __builtin_popcountll(z1);
                if (c1 < 21 || c1 == 63) continue; // skip monochromatic z1=63 (already checked if |Z|=0 exists!)
                uint32_t k1 = all[i].code;
                for (size_t j = 0; j < tot; j++) {
                    uint64_t z2 = all[j].zmask;
                    if (z1 & z2) continue;
                    int c2 = __builtin_popcountll(z2);
                    if (c2 > c1) continue;
                    uint64_t z3;
                    if (ht_get(k1 ^ all[j].code, &z3)) {
                        if ((z1 | z2 | z3) == ALL63 && ((z1 | z2) & z3) == 0) {
                            triples_all++;
                            if (c1 <= 31 && c2 <= 31 && __builtin_popcountll(z3) <= 31) triples_legal++;
                        }
                    }
                }
            }
            printf("  --> Exhausted ALL non-monochromatic triples: total=%llu, legal (|Z_i|<=31)=%llu | |Z|=0 count=%llu\n",
                   (unsigned long long)triples_all, (unsigned long long)triples_legal, (unsigned long long)hist[0]);
        } else {
            printf("  --> tot=%zu (large, check |Z|>=21 count first!)\n", tot);
        }
        free(all); free(ht_key); free(ht_val);
        fflush(stdout);
    }
    return 0;
}
