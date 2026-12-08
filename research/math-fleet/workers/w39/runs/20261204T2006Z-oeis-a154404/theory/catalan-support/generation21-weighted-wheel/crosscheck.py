"""Independent full joint-period summation of the weighted probabilities."""
import json, math
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
C=json.loads(Path('certificate.json').read_bytes())
for case in C['cases']:
 m,k,odd=case['m'],case['k'],case['odd_target']
 w=[0]*m
 for r,v in zip((r for r in range(m) if (r%3==0)==odd),case['weights']):w[r]=v
 W=sum(w); probs=[]
 for p in map(int,C['primes']):
  a,b=0,1;F=[]
  for i in range(180):
   F.append(a);a,b=b,(a+b)%p
   if (a,b)==(0,1):break
  else:raise ValueError(p)
  P=len(F);L=math.lcm(m,P);h=defaultdict(int)
  for s in range(L):h[F[s%P]]+=w[s%m]
  probs.append(Fraction(max(h.values()),W*(L//m)))
 tails=[]
 for P in range(182,2*m+182,2):
  d=math.gcd(m,P);h=[sum(w[r::d]) for r in range(d)]
  tails.append(Fraction(2*d*(max(h[::2])+max(h[1::2])),P*W))
 tail=max(tails);bound=sum(sorted(probs+[tail]*k,reverse=True)[:k]);assert bound<3
 print(odd,k,tail,bound)
