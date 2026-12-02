import itertools
pts=list(range(1,8))
def dot(a,b): return bin(a&b).count('1')&1
# per-coordinate unknown: s = (s_1,s_2,s_4) row vectors in F2^3 for basis w=1,2,4; s(w)=xor of s_i over bits of w.
def ev(s,w):
    r=0
    for i,bw in enumerate((1,2,4)):
        if w&bw: r^=s[i]
    return r
allS=list(itertools.product(range(8),repeat=3))
def analyze(sig):
    S=[s for s in allS if all(dot(ev(s,w),sig[w])==0 for w in pts)]
    d=len(S).bit_length()-1
    valid=all(len({ev(s,w) for s in S})==4 for w in pts)   # evaluation onto sigma(w)^perp (2D)
    return d,valid
# GL3 on W2
GL=[g for g in itertools.product(range(1,8),repeat=3) if len({g[0],g[1],g[2],g[0]^g[1],g[0]^g[2],g[1]^g[2],g[0]^g[1]^g[2]})==7]
def apply(g,w):
    r=0
    for i,bw in enumerate((1,2,4)):
        if w&bw: r^=g[i]
    return r
seen=set(); classes=[]
for perm in itertools.permutations(pts):
    sig={w:perm[w-1] for w in pts}
    key=tuple(sig[w] for w in pts)
    if key in seen: continue
    orb=set()
    for g in GL:
        orb.add(tuple(sig[apply(g,w)] for w in pts))
    seen|=orb
    inv={v:w for w,v in sig.items()}
    line = (inv[1]^inv[2])==inv[4]
    normalizable = any(sorted([(inv2:={v:w for w,v in zip(pts,o)})[1],inv2[2],inv2[4]]) and (inv2[1]^inv2[2])!=inv2[4] for o in orb)
    lin = all(sig[a^b]==sig[a]^sig[b] for a in pts for b in pts if a!=b)
    classes.append((key,len(orb),lin,normalizable)+analyze(sig))
print(len(classes),"GL(W2)-classes")
for c in classes: print("sigma",c[0],"orbit",c[1],"linear" if c[2] else "nonlin","normalizable" if c[3] else "NOT-normalizable(skipped by 05b/c)","dim/coord",c[4],"VALID" if c[5] else "invalid")
nv=sum(1 for c in classes if c[5]); nvn=sum(1 for c in classes if c[5] and c[3])
print("SUMMARY: %d classes; VALID=%d; VALID normalizable=%d; VALID NOT-normalizable=%d" % (len(classes), nv, nvn, nv-nvn))
