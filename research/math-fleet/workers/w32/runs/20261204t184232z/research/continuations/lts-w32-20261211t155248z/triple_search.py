"""Exact non-factorial triple compatibility search for one common row per group."""
from search import *
from sympy import factorint
from itertools import combinations

def opt(g,trials,limit=200):
 rng=random.Random(661+g);primes=[p for p in range(5,limit,4) if prime(p)];tests=0;pair_ok=0;triples=0
 for trial in range(trials):
  raw=rng.sample(primes,2*g);P=list(zip(raw[::2],raw[1::2]));R=[residual(P,s) for s in range(1<<g)];fac={r:Counter(factorint(r)) for r in set(R)};opts=[[] for _ in R]
  for s,t in combinations(range(1<<g),2):
   H={h for h in range(g) if (s^t)>>h&1};d=len(H);tests+=1
   a=fac[R[s]]-fac[R[t]];b=fac[R[t]]-fac[R[s]]
   if len(a)!=d or len(b)!=d or any(v!=1 for v in a.values()) or any(v!=1 for v in b.values()) or any(p in raw or p%4!=1 for p in list(a)+list(b)):continue
   a,b=set(a),set(b);opts[s].append((t,H,a,b));opts[t].append((s,H,b,a));pair_ok+=1
  for s,os in enumerate(opts):
   for (t,H,A,B),(u,J,C,D) in combinations(os,2):
    triples+=1;I=H&J
    if len(A&C)!=len(I) or len(B&D)!=len(I) or (A|C)&(B|D):continue
    # For overlap, and for the two exclusive categories, pair the factors arbitrarily.
    E={}
    for hh,aa,bb in [(I,A&C,B&D),(H-J,A-C,B-D),(J-H,C-A,D-B)]:
     assert len(hh)==len(aa)==len(bb)
     for h,a,b in zip(sorted(hh),sorted(aa),sorted(bb)):
      E[h]=[int(b),int(a)] if not(s>>h&1) else [int(a),int(b)]
    c=[E.get(h) for h in range(g)]
    # The equality is after multiplying the common factors (unchanged groups cancel).
    common=[row if row else [1,1] for row in c];labels=[R[x]*prod(common[h][(x>>h)&1] for h in range(g)) for x in (s,t,u)]
    assert len(set(labels))==1
    return dict(g=g,found=True,trial=trial,P=P,C=c,R=R,w=[[s,t],[s,u]],label=labels[0],tests=tests,pair_ok=pair_ok,triple_tests=triples)
 return dict(g=g,found=False,trials=trials,tests=tests,pair_ok=pair_ok,triple_tests=triples)
from math import prod
if __name__=='__main__':
 import sys
 g=int(sys.argv[1]);n=int(sys.argv[2]);print(json.dumps(opt(g,n),indent=2))
