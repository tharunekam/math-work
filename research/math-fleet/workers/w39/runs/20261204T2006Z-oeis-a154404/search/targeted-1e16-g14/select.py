import json, math
from collections import Counter
from pathlib import Path
# Exact activation boundaries, with room for wheel-prime exceptions.
A,B=10**16,2*10**16
f=[0,1]
while f[-1]<=B: f.append(f[-1]+f[-2])
c=[1,1]
while c[-1]<=B:
    t=len(c)-1
    c.append(c[-1]*(4*t+2)//(t+2))
shifts=Counter(x+y for x in f[2:] for y in c[1:] if x+y+3<=B)
bounds=sorted({A,B}|{h+3 for h in shifts if A<h+3<B})
a,b=max(zip(bounds,bounds[1:]),key=lambda p:p[1]-p[0])
lo,hi=a+128,b-1
assert lo<=hi
h=sorted(x for x in shifts if x+3<=lo)
assert h==sorted(x for x in shifts if x+3<=hi)
assert lo-max(h)>31
P=[2,3,5,7,11,13,17,19,23,29,31]
width=256
full=(1<<len(h))-1
states=[[(0,full)],[(1,full)]]
mod=2
for q in P[1:]:
    masks=[full]*q
    for i,x in enumerate(h): masks[x%q]^=1<<i
    if mod==2:
        states=[[(r,mask&masks2)] for r,mask,masks2 in [(0,full,sum(1<<i for i,x in enumerate(h) if x%2==1)),(1,full,sum(1<<i for i,x in enumerate(h) if x%2==0))]]
    out=[]
    for parity in states:
        cand=[]
        for r,mask in parity:
            for j in range(q):
                rr=r+j*mod
                z=mask&masks[rr%q]
                cand.append((z.bit_count(),rr,z))
        cand.sort()
        out.append([(r,z) for _,r,z in cand[:width]])
    states=out
    mod*=q
rows=[]
for r,z in states[0]+states[1]:
    first=lo+(r-lo)%mod
    count=max(0,(hi-first)//mod+1)
    hs=[h[i] for i in range(len(h)) if (z>>i)&1]
    assert hs==[x for x in h if math.gcd(r-x,mod)==1]
    if count: rows.append([r,first,count,hs])
with open('input.txt','w') as o:
    print(lo,hi,mod,len(h),len(rows),file=o)
    for x in h: print(x,shifts[x],file=o)
    for r,first,count,hs in rows:
        print(r,first,count,len(hs),*hs,file=o)
print(json.dumps(dict(band=[A,B],activation_gap=[a,b],interval=[lo,hi],modulus=mod,shifts=len(h),pairs=sum(shifts[x] for x in h),phases=len(rows),targets=sum(x[2] for x in rows),survivor_range=[min(len(x[3]) for x in rows),max(len(x[3]) for x in rows)],beam_width_per_parity=width),sort_keys=True))
