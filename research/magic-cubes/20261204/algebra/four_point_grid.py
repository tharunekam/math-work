"""Search a common Fermat cubic for a fourth point admitting three compatible differences."""
from slope_grid import *
from itertools import combinations
from functools import lru_cache
PRIMES=[7,13,19,31,37,43,61,67,73,79]
@lru_cache(None)
def crtlist(p):
 return {r:pow(r,(p-1)//3,p) for r in range(1,p)}
def signature(f):
 n=f.numerator;d=f.denominator;sig=[]
 for p in PRIMES:
  nn=n;dd=d;e=0
  while nn%p==0:nn//=p;e+=1
  while dd%p==0:dd//=p;e-=1
  c=crtlist(p);sig.append((e%3,c[nn%p]*pow(c[dd%p],-1,p)%p))
 return tuple(sig)
def root3(f):
 n,a=sy.integer_nthroot(abs(f.numerator),3);d,b=sy.integer_nthroot(f.denominator,3)
 return F(n if f>0 else -n,d) if a and b else None
def test(R,D):
 B=sorted(set(x**3/(1+x**3) for x in R if x!=-1));coll=Counter()
 for k,v in enumerate(B):
  groups=defaultdict(list)
  for b in B:
   if b!=v:groups[signature(b-v)].append(b)
  for gs in groups.values():
   if len(gs)<2:continue
   for x,y in combinations(gs,2):
    if root3((x-v)/(y-v)) is not None:coll['matching_pairs']+=1
   for S in combinations(gs,3):
    q=[root3((S[0]-v)/(b-v)) for b in S]
    if any(a is None for a in q):continue
    rr=[q[j]*root3(r) for f in [lambda b:F(1),lambda b:b/v,lambda b:(1-b)/(1-v)] for j,b in enumerate(S) for r in [f(b)]]
    if len(set(rr))<9:coll['repeated']+=1;continue
    coll['signed_witnesses']+=1
    print('GRID',D,v,S,rr,'positive',min(rr)>0 or max(rr)<0,flush=True)
 coll['point_pairs']=len(B)*(len(B)-1);coll['vertex_parameters']=len(B);return coll
if __name__=='__main__':
 import sys
 H,bits,k,m,minseeds=map(int,sys.argv[1:]);stats=Counter()
 for D,S in sorted(seedsets(H).items(),key=lambda kv:-len(kv[1])):
  if len(S)<minseeds:continue
  R=candidates(S,D,bits,k,m);ans=test(R,D);stats.update(ans);stats['classes']+=1
  if ans['matching_pairs']:print('matches',D,dict(ans),flush=True)
 print('stats',dict(stats),flush=True)
