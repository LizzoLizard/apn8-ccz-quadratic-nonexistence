# TEST: For A_1(W_1) = Alt_3(F_4) (the canonical 6D constant-rank-4 subspace of Alt_6(F_2)),
# can ANY pair of F_2-linear maps (L_1, L_2) : F_4^3 -> F_4^3 (72 bits!) satisfy:
#   1. For EVERY b in F_4^3 \ {0}, ker(C(b)^T) cap (F_4 * b) has dim 1, AND
#   2. The 3 vectors u_b, u_{w b}, u_{w^2 b} are all 3 distinct nonzero vectors of F_4 * b!
#
# Recall our algebraic derivation: on EVERY one of the 21 F_4-lines P_b = F_4 * b,
# the two 2x2 matrices M_1(P_b), M_2(P_b) MUST satisfy:
#   (M_1 == 0 and det(M_2) == 1) OR (M_2 == 0 and det(M_1) == 1) OR (M_1 == M_2 and det(M_1) == 1)!
# Wait: THAT MEANS on EVERY F_4-line P_b, the bilinear form:
#   rank of [M_1(P_b) | M_2(P_b)]? NO — simply there exists (l1, l2) != (0, 0) in F_2^2 such that
#   l1 * M_1(P_b) + l2 * M_2(P_b) == 0!!
# Let's FIRST verify that 2x2 lemma exhaustively across ALL 256 pairs (M_1, M_2) in M_2(F_2)^2!

def mat2_apply(M, v):
    # M is 4-bit int: row 0 = M&3, row 1 = (M>>2)&3
    r0 = M & 3; r1 = (M >> 2) & 3
    y0 = bin(r0 & v).count("1") & 1
    y1 = bin(r1 & v).count("1") & 1
    return y0 | (y1 << 1)

valid_2x2 = []
for M1 in range(16):
    for M2 in range(16):
        # For each v in {1, 2, 3}, find u in {1, 2, 3} with u . (M1 v) == 0 and u . (M2 v) == 0
        us = []
        ok = True
        for v in (1, 2, 3):
            w1 = mat2_apply(M1, v)
            w2 = mat2_apply(M2, v)
            # ker = {u in {1,2,3} : u.w1 == 0 and u.w2 == 0}
            ker = [u for u in (1, 2, 3) if (bin(u & w1).count("1") & 1) == 0 and (bin(u & w2).count("1") & 1) == 0]
            if len(ker) != 1: ok = False; break
            us.append(ker[0])
        if ok and len(set(us)) == 3:
            valid_2x2.append((M1, M2))

print(f"Exhaustive M_2(F_2)^2 (256 pairs): valid bijection pairs = {len(valid_2x2)}")
bad_dep = 0
for M1, M2 in valid_2x2:
    if not (M1 == 0 or M2 == 0 or M1 == M2):
        bad_dep += 1
        print("  COUNTEREXAMPLE:", M1, M2)
print(f"Pairs NOT satisfying (M1=0 or M2=0 or M1=M2): {bad_dep}")

# WHOA!! Now check globally on ALL 21 F_4-lines of F_4^3!
# Suppose L_1, L_2 are F_2-linear maps F_4^3 -> F_4^3 such that on EVERY one of the 21 F_4-lines P_ell,
# the restricted 2x2 matrices M_1(ell), M_2(ell) satisfy M_1(ell) = 0, M_2(ell) = 0, or M_1(ell) = M_2(ell)
# AND the nonzero one is invertible!
# Let color(ell) in {1, 2, 3} be: 1 if M_1=0, 2 if M_2=0, 3 if M_1=M_2!
# Notice that on ANY 2D F_4-plane (which contains 5 F_4-lines = PG(1, 4)!),
# wait: c_k(u, v) = u . L_k(v) is bilinear on F_4^3!
# Check by exact GF(2) / SAT (or quick check on PG(1, 4) = F_4^2 first!) whether a non-monochromatic coloring exists!
# Represent F_4 = {0, 1, 2, 3} with mul4:
mul4 = [
    [0,0,0,0],
    [0,1,2,3],
    [0,2,3,1],
    [0,3,1,2],
]
def f4_scale(c, v):
    return mul4[c][v & 3] | (mul4[c][(v >> 2) & 3] << 2) | (mul4[c][(v >> 4) & 3] << 4)

# Test on F_4^2 (5 lines, 4-bit vectors, bilinear form = 16 bits each -> 32 bits! Can check ALL or exact algebra!)
# On F_4^2: 5 lines: (1,0), (0,1), (1,1), (1,2), (1,3)
lines_f4_2 = [1, 4, 5, 9, 13] # (1,0)=1, (0,1)=4, (1,1)=5, (1,2)=9, (1,3)=13
def f4_2_scale(c, v): return mul4[c][v & 3] | (mul4[c][(v >> 2) & 3] << 2)

# Find ALL 4x4 matrices B (16 bits) that are INVERTIBLE on at least 1 of the 5 lines, or ZERO on some subset of lines!
# Wait: for a 4x4 matrix B, on each line L = {v, wv}, the 2x2 restriction is 4 linear bits of B!
# Compute the EXACT 4-bit linear map B -> M_B(ell) for all 5 lines!
# Wait: there are only 2^16 = 65,536 4x4 matrices! Let's classify ALL 65,536 by their zero-line set & invertible-line set!
zero_masks = {}
for B in range(65536):
    # apply B to 4-bit vector x: row i = (B >> (4*i)) & 15
    rows = [(B >> (4*i)) & 15 for i in range(4)]
    def app(x):
        y = 0
        for i in range(4):
            if bin(rows[i] & x).count("1") & 1: y |= (1 << i)
        return y
    zmask = 0; imask = 0
    for li, b in enumerate(lines_f4_2):
        wb = f4_2_scale(2, b)
        # 2x2 matrix entries: m00 = b.app(b), m01 = b.app(wb), m10 = wb.app(b), m11 = wb.app(wb)
        ab = app(b); awb = app(wb)
        m00 = bin(b & ab).count("1") & 1
        m01 = bin(b & awb).count("1") & 1
        m10 = bin(wb & ab).count("1") & 1
        m11 = bin(wb & awb).count("1") & 1
        if (m00 | m01 | m10 | m11) == 0: zmask |= (1 << li)
        if ((m00 & m11) ^ (m01 & m10)) == 1: imask |= (1 << li)
    zero_masks[(zmask, imask)] = zero_masks.get((zmask, imask), 0) + 1

# A valid pair (B1, B2) on F_4^2 has on EVERY line li in 0..4:
#   - color 1: B1 zero, B2 inv
#   - color 2: B2 zero, B1 inv
#   - color 3: B1^B2 zero, B1 inv (and B2 inv)!
# Check what subsets Z subset {0..4} can be the zero-set of a matrix B that is INVERTIBLE on all remaining lines!
good_z = sorted({zm for (zm, im) in zero_masks if (zm | im) == 31})
print(f"On PG(1, 4) = F_4^2 (5 lines): subsets Z where a 4x4 matrix is ZERO on Z and INVERTIBLE on Z^c:")
for zm in good_z:
    cnt = sum(c for (z, im), c in zero_masks.items() if z == zm and (z | im) == 31)
    print(f"  Z = {zm:05b} (|Z|={bin(zm).count('1')}): {cnt} matrices")

# Check if ANY non-monochromatic triple (B1, B2, B1^B2) exists on F_4^2!
# i.e. B1, B2 with z1 | z2 | z3 == 31, and on EVERY line not in z1, B1 is inv, etc.!
# Note: since Z_1, Z_2, Z_3 are pairwise disjoint (if a line is in z1 and z2, both M1=M2=0, NOT invertible!),
# Z_1, Z_2, Z_3 must PARTITION {0, 1, 2, 3, 4}!
# Check directly over all B1 in good_matrices (those with z1 | i1 == 31 and z1 != 31):
good_mats = {}
for B in range(65536):
    rows = [(B >> (4*i)) & 15 for i in range(4)]
    def app(x):
        y = 0
        for i in range(4):
            if bin(rows[i] & x).count("1") & 1: y |= (1 << i)
        return y
    zmask = 0; imask = 0
    for li, b in enumerate(lines_f4_2):
        wb = f4_2_scale(2, b)
        ab = app(b); awb = app(wb)
        m00 = bin(b & ab).count("1") & 1; m01 = bin(b & awb).count("1") & 1
        m10 = bin(wb & ab).count("1") & 1; m11 = bin(wb & awb).count("1") & 1
        if (m00 | m01 | m10 | m11) == 0: zmask |= (1 << li)
        if ((m00 & m11) ^ (m01 & m10)) == 1: imask |= (1 << li)
    if (zmask | imask) == 31:
        good_mats[B] = zmask

nonmono = 0; mono = 0
nonmono_z = set()
glist = list(good_mats.items())
for B1, z1 in glist:
    if z1 == 31: continue
    for B2, z2 in glist:
        if z2 == 31: continue
        if z1 & z2: continue
        B3 = B1 ^ B2
        if B3 in good_mats:
            z3 = good_mats[B3]
            if (z1 | z2 | z3) == 31 and (z1 & z3) == 0 and (z2 & z3) == 0:
                if z1 == 0 and z2 == 0 and z3 == 31: mono += 1
                else:
                    nonmono += 1
                    nonmono_z.add((bin(z1).count("1"), bin(z2).count("1"), bin(z3).count("1")))
print(f"PG(1, 4) exhaustive pair check: monochromatic={mono}, NON-MONOCHROMATIC={nonmono}, size triples={sorted(nonmono_z)}")
