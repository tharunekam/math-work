from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
import json
# Directed H_a -> H_b has twice-residue 1/(b-a) at p=(a+b)/2.
# Internal integer pole correcting lists: signed, distinct, even differences.
D=24
corr=defaultdict(list)
for k in range(1,4):
    for ds in combinations([d for d in range(-D,D+1,2) if d],k):
        s=sum((F(1,d) for d in ds),F(0))
        if not s or any(sum((F(1,d) for d in sub),F(0))==0 for j in range(1,k) for sub in combinations(ds,j)):continue
        corr[s].append(ds)
corr[F(0)].append(())
def valid(es):
    if len(set(a for a,b in es))!=len(es) or len(set(b for a,b in es))!=len(es):return False
    out=dict(es)
    for a in out:
        s=set()
        while a in out:
            if a in s:return False
            s.add(a);a=out[a]
    return True
# use tuple (kind, number) until translation, so negative offsets are unambiguous.
def bridge(p,q,l,t):
    # charge -t/l at p and +t/l at q. q-p = +/-2l
    u=(p+q)//2
    h=(0,u);lo=(1,l)
    return (h,lo) if (q-p)*t>0 else (lo,h)
def hh(p,d):return ((0,p-d//2),(0,p+d//2))
def normalize(es):
    mn=min(v for e in es for k,v in e if k==0)
    return tuple(sorted(tuple(v-mn if k==0 else -v for k,v in e) for e in es))
def exact(es):
    res=defaultdict(F)
    for a,b in es:
        if a>=0 and b>=0:res[a+b]+=F(1,b-a)
        elif a>=0:res[2*(a-b)]+=F(1,-b);res[2*(a+b)]-=F(1,-b)
        elif b>=0:res[2*(b-a)]-=F(1,-a);res[2*(b+a)]+=F(1,-a)
        else:raise AssertionError('low-low')
    return not any(res.values())
# Central label-one bridge, one further bridge on each endpoint; require distinct poles.
# Explore even and odd side labels independently, but limit all to <= 10.
found=set();tested=0;hist=defaultdict(int)
for l,r in product(range(2,11),repeat=2):
  for el,er,tl,tr in product((-1,1),repeat=4):
    p,q=0,2; a=p+2*el*l;b=q+2*er*r
    if len({a,b,p,q})<4:continue
    base=[bridge(p,q,1,1),bridge(p,a,l,tl),bridge(q,b,r,tr)]
    if not valid(base):continue
    charges=[-1-F(tl,l),1-F(tr,r),F(tl,l),F(tr,r)]
    choices=[corr[-w] for w in charges]
    if not all(choices):continue
    for ds in product(*choices):
      tested+=1
      es=base+[hh(pole,d) for pole,ls in zip((p,q,a,b),ds) for d in ls]
      if not valid(es):continue
      row=normalize(es)
      assert exact(row)
      span=max(v for e in row for v in e if v>=0)
      if span<=72:found.add(row)
# irreducible exact subsets: only keep minimal neutral configurations.
minimal=[]
for row in sorted(found,key=lambda e:(len(e),max(v for a in e for v in a),e)):
    # exact test proper subsets
    if any(exact(s) for k in range(1,len(row)) for s in combinations(row,k)):continue
    minimal.append(row);hist[len(row)]+=1
Q=[(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]
placements={}
for C in [42,50,58,66,74,82,90,94]:
    slots={(u,k) for e in Q for k in range(2) for u in range(C-e[k]-8,-1,-8)}
    roof=max(u for u,k in slots)
    n=0;uniq=set()
    for row in minimal:
      span=max(v for e in row for v in e if v>=0)
      for t in range(roof-span+1):
        es=tuple((a+t if a>=0 else a,b+t if b>=0 else b) for a,b in row)
        if all(v<0 or (v,k) in slots for e in es for k,v in enumerate(e)):uniq.add(es)
    placements[C]=len(uniq)
print(json.dumps(dict(tested=tested,raw=len(found),minimal=len(minimal),hist=hist,placements=placements,shortest= minimal[:10],rows=minimal),indent=2))
