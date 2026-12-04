"""Split the tensors printed by alt3_tensor_census (lines 'T l N0 N1 N2 N3', hex) by
(i) linearity of the radical map x -> beta_x and (ii) rank of the span of the values c(e_r, e_i).
Also checks the four representatives ORB_M4[0..3].
Usage: ./alt3_tensor_census 1 8 8 | python3 -I alt3_tensor_split.py"""
import sys
from collections import Counter

def A1x(r, x):
    x0, x1, x2 = x & 1, (x >> 1) & 1, (x >> 2) & 1
    return [(x2 << 1) | (x1 << 2), x2 | (x0 << 2), x1 | (x0 << 1), 0][r]

def cval(N, u, x):
    v = 0
    for i in range(4):
        if (x >> i) & 1:
            for r in range(4):
                if (u >> r) & 1:
                    v ^= (N[i] >> (4 * r)) & 15
    return v

def beta(N, x):
    b = 0
    for u in range(1, 16):
        a = 0
        for r in range(4):
            if (u >> r) & 1:
                a ^= A1x(r, x)
        if a == 0 and cval(N, u, x) == 0:
            if b:
                return 0
            b = u
    return b

def rank(vs):
    basis = []
    for v in vs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)

def classify(N):
    B = [0] + [beta(N, x) for x in range(1, 16)]
    valid = all(B[1:]) and len(set(B[1:])) == 15
    linear = all(B[x ^ y] == B[x] ^ B[y] for x in range(16) for y in range(16))
    span = rank([(N[i] >> (4 * r)) & 15 for i in range(4) for r in range(4)])
    return valid, linear, span

cnt = Counter()
for line in sys.stdin:
    N = [int(t, 16) for t in line.split()[2:6]]
    valid, linear, span = classify(N)
    assert valid
    cnt[("linear" if linear else "nonlinear", span)] += 1
for (kind, span), v in sorted(cnt.items()):
    print(f"{kind:9s} span={span}  count={v:6d}  x2520={v * 2520}")

ORB_M4 = [[4105, 18, 8352, 19456], [4105, 18, 8612, 19456], [4105, 18, 8928, 19456], [18, 12717, 4681, 19456]]
for t, M in enumerate(ORB_M4):
    N = [0] * 4
    for i in range(4):
        for r in range(4):
            v = sum(((M[j] >> (4 * r + i)) & 1) << j for j in range(4))
            N[i] |= v << (4 * r)
    valid, linear, span = classify(N)
    print(f"ORB_M4[{t}] valid={valid} linear={linear} span={span}")
