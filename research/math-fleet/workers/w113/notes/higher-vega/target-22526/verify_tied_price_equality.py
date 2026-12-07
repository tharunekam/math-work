"""Check the exact quantitative bounds and every maximum-independent-set equality certificate in a test corpus."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from random import Random
import json
from verify_independent_price_gap import endpoint

BASE=Path(__file__).resolve().parent
def audit_graph(G,W,record):
 n=len(W);s=sum(W);wt=[F(x,s)for x in W]
 assert all(j not in ns and all(j in G[k] for k in ns)for j,ns in enumerate(G))
 assert all(not(G[u]&G[v]) for u,ns in enumerate(G)for v in ns)
 ind=[I for m in range(1<<n)if all(not (m>>i&1 and m>>j&1)for i in range(n)for j in G[i])
      for I in [tuple(i for i in range(n)if m>>i&1)]]
 a=max(sum(wt[i]for i in I)for I in ind);h=F(1,2)-a
 if not F(3,8)<=a<F(1,2):return
 true,terms=endpoint(W,G);R=a*h/2
 assert true<=R
 record['in_range_weightings']+=1;record['physical_half_endpoints']+=terms
 for I in ind:
  if sum(wt[i]for i in I)!=a:continue
  rest=set(range(n))-set(I);prices={v:sum(wt[j]for j in I if j in G[v])for v in rest}
  record['maximum_independent_sets']+=1
  cheap=[wt[v]for v in rest if prices[v]<=h]
  if cheap:
   z=min(h,max(cheap));assert true<=R-z*z/2;record['strict_cheap_vertex_checks']+=1
  else:
   for eps in [a/2,F(1,100),F(1,2*s),F(1,5*s)]:
    T={v for v in rest if a/2-eps<prices[v]<=a/2}
    m=max(sum(wt[v]for v in T&G[j])for j in I)
    lam=max(0,h-m)
    g=F(3,4)*(eps*lam/(a+eps))**2
    assert true<=R-g
    record['quantitative_price_band_checks']+=1
    record['strict_price_band_checks']+=(g>0)
  if true==R:
   tie={v for v in rest if prices[v]==a/2}
   assert not cheap and any(sum(wt[v]for v in tie&G[j])>=h for j in I)
   record['equal_maximizer_sets_with_tied_star']+=1

def run():
 rng=Random(200050);res=Counter()
 for k in (2,3,4):
  N=3*k-1
  graph=[{(i+j)%N for j in range(k,2*k)}for i in range(N)]
  for _ in range(220):
   domain=sorted(rng.sample(range(N),rng.randint(min(5,N),min(8,N))))
   G=[{b for b,y in enumerate(domain)if y in graph[x]}for x in domain]
   W=[rng.randrange(1,8)for x in domain];audit_graph(G,W,res)
 for sizes in ((1,1,1,1,1),(2,1,1,1,1),(2,1,2,1,1),(1,2,1,1,2)):
  colors=[j for j,k in enumerate(sizes)for _ in range(k)]
  G=[{k for k,b in enumerate(colors)if (b-a)%5 in (1,4)}for a in colors]
  W=[2//sizes[c]for c in colors]
  audit_graph(G,W,res)
 assert res['equal_maximizer_sets_with_tied_star']>=20
 assert res['strict_cheap_vertex_checks'] and res['strict_price_band_checks']
 return dict(original_note='Strict-independence-bound-at-two-fifths.md',exact_arithmetic=dict(res),
             physical_endpoint_verifier_sha256=sha256((BASE/'verify_independent_price_gap.py').read_bytes()).hexdigest())
if __name__=='__main__':print(json.dumps(run(),indent=2))
