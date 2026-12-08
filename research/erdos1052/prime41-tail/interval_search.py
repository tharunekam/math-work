"""Integer outward-rounded interval search for the residual repeated-41 branch."""
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import prod
from collections import Counter
from sympy import isprime
import sys,json,time,os

S = 10**20
CUT = int(os.getenv('CUT','10000000000'))
SCAN = int(os.getenv('SCAN','10000000000000'))
DEPTH=int(os.getenv('DEPTH','2'))
STEPS=int(os.getenv('STEPS','500000'))
co=[3,5,7,13,127,163,1303,3301,3361,8191]
initial=(1303,3301,3361,8191)
mult=sorted(2**a*41**b for a in range(1,50) for b in range(12) if 2**a*41**b<=2048)
AB=45
CB=9
M=sorted(2**a*41**b for a in range(1,AB+1) for b in range(CB+1))
n,d=prod(p+1 for p in co),prod(co)
def ceil(x,y):return (x+y-1)//y
@cache
def prime(p):return bool(isprime(p))
@cache
def budget(p,depth):
    if not depth:return ceil(2*S,p-1)
    extra=ceil(2*S,2050*p-2)
    for k in mult:
        q=k*p-1
        if ceil(2*S,q-1)<=extra:break
        if prime(q):extra=max(extra,budget(q,depth-1))
    return ceil(S,p-1)+extra
def subsets(U):
    out=[(1,0)]
    for i,q in enumerate(U):
        out.extend([(t*q,m+(1<<i)) for t,m in out])
    return out
@cache
def all_base(t):
    # Beyond the enumerated rectangle, p-1 is at least half its defining product.
    # Sum outside rectangle ≤ 4/t [41/(40*2^AB) + 1/(40*41^CB)].
    tail=ceil(4*41*S,40*2**AB*t)+ceil(4*S,40*41**CB*t)
    lst=[]
    for z in M:
        p=z*t-1
        if p<=18128:continue
        if p>SCAN:
            if t==1:tail+=ceil(2*S,p-1)
            continue
        if prime(p):lst.append(p)
    return tuple(lst),tail
def next_and_bound(U,cut):
    # Multiple distinct bases using a nonempty subset of U cannot reuse an element of U.
    # For each exactly consumed subset, use the largest remaining possible individual budget.
    first=10**100;mask0=None
    rows=[];sm=0
    for t,mask in subsets(U):
        if t>SCAN//2:
            if mask:rows.append((mask,ceil(2*S,2*t-2)))
            continue
        targets,tail=all_base(t)
        left=[p for p in targets if p>cut]
        if mask:
            lim=max([budget(x,DEPTH) for x in left]+[ceil(2*S,SCAN-1)]) if left else ceil(2*S,SCAN-1)
            rows.append((mask,lim))
        else:
            sm=sum(budget(x,DEPTH) for x in left)+tail
        if left and left[0]<first:first=left[0];mask0=mask
    @cache
    def pack(available):
        if not available:return 0
        bit=available & -available
        ans=pack(available^bit)
        for mask,lim in rows:
            if mask&bit and mask&available==mask:
                ans=max(ans,lim+pack(available^mask))
        return ans
    return first,mask0,sm+pack((1<<len(U))-1)
count=Counter();blocked=[];samples=[];best=10**40;decisions=Counter()
start=time.monotonic()
def visit(U,cut,N,D,known):
    global best
    count['visited']+=1
    if count['visited']%10000==0:print(count,'sec',round(time.monotonic()-start,2),flush=True)
    if count['visited']>STEPS:raise RuntimeError('step limit')
    if N>=2*D:count['overshoot']+=1;return
    with_special=(2**128+1)**2*N
    twice_D=2*D*2**256
    # 2 > N/D*(1+2^-128)^2/(1-mass/S) iff mass/S < 1-with_special/twice_D
    gap=(twice_D-with_special)*S//twice_D
    p,mask,mass=next_and_bound(U,cut)
    if mass<gap:count['short']+=1; return
    if p>CUT:
        count['open']+=1
        if len(samples)<int(os.getenv('SAMPLES','20')):samples.append([list(known),list(U),cut,gap,mass,p])
        best=min(best,mass-gap);return
    decisions[p]+=1
    # All future roots w.r.t. current included support are >= the smallest eligible prime.
    visit(tuple(sorted([v for i,v in enumerate(U) if not mask>>i&1]+[p])),p,N*(p+1),D*p,known+(p,))
    visit(U,p,N,D,known)
if __name__ != '__main__':
    raise SystemExit('use the module preamble')
try:visit(initial,18128,n,d,())
except RuntimeError as e:count['step_limit']=1
out={'cut':CUT,'precision':S,'scan':SCAN,'depth':DEPTH,'counts':dict(count),'samples':samples,'decisions':dict(decisions.most_common(35)),'best_margin':best,'elapsed':time.monotonic()-start}
print(json.dumps(out),flush=True)
