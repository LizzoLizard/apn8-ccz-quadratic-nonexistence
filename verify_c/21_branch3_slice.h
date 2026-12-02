/* Exhaust the known four normalized mixed tensors for the swapped side. */
static uint8_t transforms[20160][16];
static unsigned nt;
static uint8_t use_transform[4][20160];
static uint16_t blocked[4][16][16];

typedef struct {
    uint16_t blocked[128];
} SliceTemplate;
static SliceTemplate *templates[16];
static int counts[16];
static uint16_t shifted[16][65536];
static void prepare_slices(void) {
    for (unsigned m = 0; m < 65536; ++m) {
        uint8_t images[16];
        unsigned mask = 0;
        for (int v = 0; v < 16; ++v) {
            images[v] = mv4(m, v);
            mask |= 1u << images[v];
        }
        if (mask == 65535) memcpy(transforms[nt++], images, 16);
    }
    if (nt != 20160) abort();
    // T and A*T differ only by an automorphism of the swapped tensor.
    // Lexicographic order on the four columns selects one in each orbit.
    for (int c = 0; c < 4; ++c) {
        uint16_t bs[4096], cs[4096];
        int ng = find_aut_alt3(c, bs, cs);
        for (unsigned t = 0; t < nt; ++t) {
            use_transform[c][t] = 1;
            for (int g = 0; g < ng; ++g) {
                int cmp = 0;
                for (int x = 1; x <= 8 && !cmp; x *= 2)
                    cmp = (int)mv4(slice_aut_a[g],transforms[t][x]) - transforms[t][x];
                if (cmp < 0) { use_transform[c][t] = 0; break; }
            }
        }
    }
    for (int c = 0; c < 4; ++c) for (int y = 1; y < 16; ++y)
        for (int z = 0; z < 16; ++z) {
            int q = eval_Q1(y^z)^eval_Q1(y)^eval_Q1(z);
            for (int v = 1; v < 16; ++v)
                if (eval_B1_alt3(ORB_M4[c], y, v) == q)
                    blocked[c][y][z] |= 1u << v;
        }
    for (int v = 0; v < 16; ++v)
        for (unsigned m = 1; m < 65536; ++m)
            shifted[v][m] = shifted[v][m & (m-1)] | (1u << (__builtin_ctz(m)^v));
    for (int r = 1; r < 16; ++r) {
        templates[r] = (SliceTemplate*)calloc(5376, sizeof(SliceTemplate));
        for (unsigned t = 0; t < nt; ++t) if (transforms[t][r] == 8) {
            const uint8_t *T = transforms[t];
            for (int c = 0; c < 4; ++c) if (use_transform[c][t]) {
                SliceTemplate *tpl = &templates[r][counts[r]++];
                unsigned i = 0;
                for (int y = 1; y < 16; ++y)
                    for (int z = 0; z < 16; ++z) if (z < (z^y))
                        tpl->blocked[i++] = blocked[c][T[y]][T[z]];
                if (i != 120) abort();
            }
        }
    }
}

/* Enumerate linear images on a basis. Shifted masks enforce all other
   points of its span without iterating over the final basis image. */
static int fits_masks(const uint16_t allowed[16]) {
    int basis[16] = {0};
    unsigned domain = 1;
    for (int d = 1; d <= 8; d *= 2) {
        int best = 17, x0 = 0;
        for (int x = 1; x < 16; ++x) if (!(domain & (1u<<x))) {
            int n = __builtin_popcount(allowed[x]);
            if (n < best) { best = n; x0 = x; }
        }
        for (int i = 0; i < d; ++i) {
            basis[i+d] = x0 ^ basis[i];
            domain |= 1u<<basis[i+d];
        }
    }
    uint16_t m[16];
    for (int i = 1; i < 16; ++i) m[i] = allowed[basis[i]];
    for (unsigned p = m[1]; p; p &= p-1) {
        int a = __builtin_ctz(p);
        unsigned q = m[2] & shifted[a][m[3]];
        for (; q; q &= q-1) {
            int b = __builtin_ctz(q), ab = a^b;
            unsigned r = m[4] & shifted[a][m[5]] & shifted[b][m[6]] & shifted[ab][m[7]];
            unsigned last = m[8] & shifted[a][m[9]] & shifted[b][m[10]] & shifted[ab][m[11]];
            unsigned tail = m[12] & shifted[a][m[13]] & shifted[b][m[14]] & shifted[ab][m[15]];
            if (!last || !tail) continue;
            for (; r; r &= r-1) if (last & shifted[__builtin_ctz(r)][tail]) return 1;
        }
    }
    return 0;
}

static uint16_t slice_survivors(uint32_t P, int ci, uint16_t candidates) {
    uint8_t eq[16][120];
    int idx = 0;
    int n[16] = {0};
    for (int y = 1; y < 16; ++y) for (int z = 0; z < 16; ++z) {
        if (z > (z^y)) continue;
        unsigned pyz = 0;
        for (int k = 0; k < 6; ++k) {
            unsigned a = PR4[k][0], b = PR4[k][1];
            if ((((y>>a)&(z>>b)) ^ ((y>>b)&(z>>a))) & 1)
                for (int r = 0; r < 4; ++r) pyz ^= ((P>>(6*r+k)) & 1u) << r;
        }
        for (int x = 1; x < 16; ++x)
            if (eval_B1_alt3(ORB_M4[ci], x, y) == pyz)
                eq[x][n[x]++] = idx;
        ++idx;
    }
    uint16_t found = 0;
    for (int r = 1; r < 16; ++r) if (candidates & (1u<<r)) {
        for (int t = 0; t < counts[r]; ++t) {
            const SliceTemplate *tpl = &templates[r][t];
            uint16_t allowed[16] = {0};
            int x = 1;
            for (; x < 16; ++x) {
                unsigned bad = 1;
                for (int j = 0; j < n[x]; ++j) bad |= tpl->blocked[eq[x][j]];
                allowed[x] = (uint16_t)~bad;
                if (!allowed[x]) break;
            }
            if (x == 16 && fits_masks(allowed)) {
                found |= 1u << r;
                break;
            }
        }
    }
    return found;
}

static void report_slice_work(int ci, const uint32_t *orbits, const uint16_t *radicals,
                              int start, int end) {
    unsigned count = 0, empty = 0;
    for (int i = start; i < end; ++i) {
        uint16_t survivors = slice_survivors(orbits[i], ci, radicals[i]);
        count += __builtin_popcount(survivors);
        empty += survivors == 0;
    }
    printf("WORK ci=%d [%d..%d) orbits=%d r0pairs=%u empty=%u\n",
           ci, start, end, end - start, count, empty);
}
