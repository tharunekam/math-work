from itertools import combinations, product
from collections import Counter
P=list(product(range(3),repeat=2))
V=[(x,y,(x+y)%3,(x-y)%3) for x,y in P]
counts=Counter(); hist=Counter()
for major in range(2):
 for ds in product(range(3), repeat=3):
  stable=[(major,ds[0]),(major,ds[1]),(1-major,ds[2])]
  n=Counter(stable)
  for special in range(4):
   for L in combinations(V,4):
    counts['raw']+=1
    lines=Counter((t,row[t]) for row in L for t in range(4))
    f={(t,d):n[t,d]+lines[t,d]-1+(t==special) for t,d in product(range(4),range(3))}
    if min(f.values())<0 or any(sum(n[t,row[t]] for t in range(4))==3 for row in L): continue
    counts['weights']+=1
    for bits in product((0,1),repeat=4):
     if all(bits):continue
     q=Counter(stable); qp=Counter()
     for bit,row in zip(bits,L):
      (q if bit else qp).update((t,row[t]) for t in range(4))
     if any(max(q[c],qp[c])>3 or (q[c] and qp[c] and q[c]+qp[c]!=2) for c in f):continue
     counts['packing']+=1
     mixed={c for c in f if q[c] and qp[c]}
     if any(f[c]==0 for c in mixed):continue
     omit_options=[[t for t in range(4) if (t,row[t]) not in mixed] for row in L]
     for omit in product(*omit_options):
      active=n.copy()
      active.update((t,row[t]) for row,skip in zip(L,omit) for t in range(4) if t!=skip)
      lower=[0]*4;upper=[0]*4
      for (t,d),w in f.items():
       c=(t,d)
       if c in mixed: lo,hi=1,3
       else:
        lo=max(active[c],int(w>0));hi=active[c]+3-q[c]-qp[c]
       if lo>hi:break
       lower[t]+=lo;upper[t]+=hi
      else:
       if all(lower[t]<=size<=upper[t] for t,size in enumerate((4,4,2,2))):
        counts['active']+=1;hist[special,sum(bits)]+=1;break
assert counts=={'raw':27216,'weights':7380,'packing':11592,'active':6264}, counts
print(dict(counts))
print(sorted(hist.items()))
