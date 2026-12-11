"""Search actual ratio factorizations across >=2 groups and a 3-signature fiber."""
from search import *
from itertools import permutations,combinations
from sympy import factorint

def search(g,trials):
 rng=random.Random(136+g);primes=[p for p in range(5,300,4) if prime(p)];best=None;tests=0
 for trial in range(trials):
  raw=rng.sample(primes,2*g);P=list(zip(raw[::2],raw[1::2]));R=[residual(P,s) for s in range(1<<g)];fac={r:Counter(factorint(r)) for r in set(R)}
  opts=[[] for _ in R]
  for s in range(1<<g):
   for t in range(s+1,1<<g):
    hs=[h for h in range(g) if (s^t)>>h&1];d=len(hs);tests+=1
    a=fac[R[s]]-fac[R[t]];b=fac[R[t]]-fac[R[s]]
    if len(a)!=d or len(b)!=d or any(v!=1 for v in a.values()) or any(v!=1 for v in b.values()) or any(p in raw or p%4!=1 for p in list(a)+list(b)):continue
    # each pairing of ratio prime factors can be assigned to changed groups
    for aa in permutations(a):
     for bb in permutations(b):
      C={h:tuple(map(int,(bb[i],aa[i]) if not(s>>h&1) else (aa[i],bb[i]))) for i,h in enumerate(hs)}
      opts[s].append((t,C));opts[t].append((s,C))
  for s,os in enumerate(opts):
   for t,C in os:
    n=len(C);score=(1,n)
    if n>=2 and (best is None or score>tuple(best['score'])):best=dict(g=g,trial=trial,score=score,P=P,C=[C.get(h) for h in range(g)],w=[[s,t]],R=R)
    for u,D in os:
     if t==u or any(C[h]!=D[h] for h in C.keys()&D.keys()):continue
     E=C|D;allp=[p for row in E.values() for p in row]
     if len(set(allp))!=len(allp):continue
     score=(2,len(E))
     if best is None or score>tuple(best['score']):best=dict(g=g,trial=trial,score=score,P=P,C=[E.get(h) for h in range(g)],w=[[s,t],[s,u]],R=R)
  if best and best['score'][0]==2 and best['score'][1]>=2:break
 if best:best['tests']=tests;best['trials_completed']=trial+1
 return best
if __name__=='__main__': print(json.dumps([search(g,200 if g<5 else 100) for g in [3,4,5]],indent=2))
