"""Alternate verification: small exact spectra via t=x^2+x pairs and P_2(1/t)."""
from pathlib import Path
from collections import Counter
import json
P=Path(__file__).parent
exec((P/'check_gold_quintic.py').read_text().split('result=[]')[0].split('P=Path(__file__).parent')[1])
rows=[]
for ln in (P/'gold_quintic_all_small.out').read_text().splitlines():
 n,red,d,delta,b,*xs=map(int,ln.split());M=(1<<n)-1
 def f(x):return power(x,d,n,red)
 assert power(2,M,n,red)==1 and all(power(2,M//p,n,red)!=1 for p in primes(M))
 assert len(set(xs+[x^1 for x in xs]))==delta and all(f(x)^f(x^1)==b for x in xs)
 if n<=13:
  # Multiplicative inversion and quartic/quintic chart; never evaluate the original d for the census.
  counts=Counter({1:2})
  ts={mul(x,x^1,n,red) for x in range(2,M+1)}
  assert len(ts)==(1<<(n-1))-1
  for t in ts:
   u=power(t,M-1,n,red);u2=mul(u,u,n,red);u3=mul(u,u2,n,red);u4=mul(u2,u2,n,red)
   counts[mul(u,u4,n,red)^u4^u3]+=2
  assert max(counts.values())==delta and sum(counts.values())==M+1
  proof='complete independent Artin-Schreier chart census'
 else:
  assert delta==10
  proof='ten original derivative inputs plus the uniform polynomial upper bound'
 rows.append(dict(degree=n,modulus=(1<<n)|red,uniformity=delta,pair_representatives=xs,output=b,verification=proof))
print(json.dumps(rows,indent=2))
