# Generation 20: new disjoint upper unsigned-64-bit band; extended 47-prime wheel.
from collections import Counter
from math import gcd
import json
A,B=17*10**18,2**64-1
f=[0,1]
while f[-1]<=B:f.append(f[-1]+f[-2])
c=[1,1]
while c[-1]<=B:
    t=len(c)-1;c.append(c[-1]*(4*t+2)//(t+2))
inv=Counter(a+b for a in f[2:] for b in c[1:] if a+b+3<=B)
bounds=sorted({A,B}|{h+3 for h in inv if A<h+3<B})
a,b=max(zip(bounds,bounds[1:]),key=lambda ab:ab[1]-ab[0])
lo,hi=a+1024,b-1
h=sorted(x for x in inv if x+3<=lo)
assert h==sorted(x for x in inv if x+3<=hi) and lo-max(h)>47
P=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
width=4096;full=(1<<len(h))-1
states=[[(r,sum(1<<i for i,x in enumerate(h) if (r-x)%2))] for r in (0,1)]
M=2
for q in P[1:]:
    masks=[full]*q
    for i,x in enumerate(h):masks[x%q]^=1<<i
    nxt=[]
    for parity in states:
        cand=[]
        for r,z in parity:
            for j in range(q):
                rr=r+j*M;zz=z&masks[rr%q]
                cand.append((zz.bit_count(),rr,zz))
        cand.sort();nxt.append([(r,z) for _,r,z in cand[:width]])
    states=nxt;M*=q
rows=[]
for r,z in states[0]+states[1]:
    first=lo+(r-lo)%M
    if first>hi:continue
    hs=[h[i] for i in range(len(h)) if (z>>i)&1]
    assert hs==[x for x in h if gcd(r-x,M)==1]
    rows.append((r,first,(hi-first)//M+1,hs))
with open('input.txt','w') as o:
    print(lo,hi,M,len(h),len(rows),file=o)
    for x in h:print(x,inv[x],file=o)
    for r,first,count,hs in rows:print(r,first,count,len(hs),*hs,file=o)
print(json.dumps(dict(band=[A,B],activation_gap=[a,b],interval=[lo,hi],modulus=M,shifts=len(h),pairs=sum(inv[x] for x in h),phases=len(rows),targets=sum(row[2] for row in rows),survivor_range=[min(len(row[3]) for row in rows),max(len(row[3]) for row in rows)],beam_width_per_parity=width),sort_keys=True))
