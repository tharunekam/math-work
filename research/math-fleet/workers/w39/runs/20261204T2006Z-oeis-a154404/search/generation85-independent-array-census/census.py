import sys, math, numpy as np, sympy as sp
lo,N,H=map(int,sys.argv[1:]); hi=lo+N-1
assert lo>H+3 and hi<2**64
f=[0,1]
while f[-1]<=hi: f.append(f[-1]+f[-2])
c=[]
for t in range(1,100):
    v=math.comb(2*t,t)//(t+1)
    if v>hi: break
    c.append(v)
from collections import Counter
sh=Counter(a+b for a in f[2:] for b in c if a+b+3<=hi)
R=math.isqrt(hi); base=np.ones(R+1,dtype=np.bool_); base[:2]=False
for p in range(2,math.isqrt(R)+1):
    if base[p]: base[p*p::p]=False
ps=np.flatnonzero(base)
left=lo-H; seg=np.ones(N+H,dtype=np.bool_)
for p in ps:
    start=max(int(p)*int(p),left+(-left%int(p)))-left
    seg[start::p]=False
# Track only uncovered offsets; all even residuals excluded by sieve (interval > 2).
active=np.arange(N,dtype=np.int64)
for h in sorted(sh):
    if h>H: break
    active=active[~seg[active+H-h]]
tests=occ=ixocc=zero=0; minimum=None
for n in active:
    n=int(n)+lo; pp=[]; ix=0
    for h,m in sorted(sh.items()):
        p=n-h
        if p<3: break
        if p%2==0: continue
        tests+=1
        if sp.isprime(p):
            assert h>H
            pp.append(p); ix+=m
    count=len(pp); print('candidate',n,count,ix,*pp)
    zero+=count==0; occ+=count; ixocc+=ix; minimum=count if minimum is None else min(minimum,count)
print('summary',lo,hi,N,H,len(sh),sum(h<=H for h in sh),len(ps),len(active),tests,zero,minimum or 0,occ,ixocc)
sys.exit(3 if zero else 0)
