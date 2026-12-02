import re,sys,glob
N={0:1667,1:28645,2:13698,3:19567}
iv={c:[] for c in N}; bad=[]; allgaps=[]; hdr=set(); tot={c:[0,0,0,0] for c in N}
pat=re.compile(r"==> (\S+) DONE ci=(\d) \[(\d+)\.\.(\d+)\) r0=\[1\.\.15\].*3D_B=(\d+)\(max=(\d+)\) 3D_A=(\d+)\(max=(\d+)\) \| 4D_ANY=(\d+)\+(\d+) \| 4D_ge170=(\d+)\+(\d+)")
for f in sys.argv[1:]:
    t=open(f).read(); n=0
    for l in t.splitlines():
        if l.startswith('[08z] A4W1'): hdr.add(l)
        if 'ovf' in l.lower() or 'overflow' in l.lower(): bad.append((f,'ovf',l))
        if 'DONE' in l:
            m=pat.search(l)
            if not m: bad.append((f,'unparsed',l)); continue
            n+=1; c=int(m[2]); a,b=int(m[3]),int(m[4])
            iv[c].append((a,b,f))
            if any(int(m[i]) for i in range(9,13)): bad.append((f,'4D',l))
            T=tot[c]; T[0]+=int(m[5]); T[1]=max(T[1],int(m[6])); T[2]+=int(m[7]); T[3]=max(T[3],int(m[8]))
    if n==0: bad.append((f,'noDONE',''))
for c in N:
    s=sorted(iv[c]); cur=0; gaps=[]; ov=0
    for a,b,f in s:
        if a>cur: gaps.append((cur,a))
        if a<cur: ov+=min(b,cur)-a
        cur=max(cur,b)
    if cur<N[c]: gaps.append((cur,N[c]))
    allgaps+=gaps
    print(f"ci={c} shards={len(s)} covered_to={cur}/{N[c]} gaps={gaps} overlap={ov} 3D_B={tot[c][0]}(max {tot[c][1]}) 3D_A={tot[c][2]}(max {tot[c][3]})")
print("headers:",hdr); print("problems:",len(bad)); [print(b) for b in bad[:20]]
ok = not bad and not allgaps and len(hdr) == 1
sys.exit(0 if ok else 1)
