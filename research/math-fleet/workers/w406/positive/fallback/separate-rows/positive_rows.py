"""Reopen all positive-three witnesses and derive explicit proper divisors for exceptional composites."""
from fractions import Fraction as Q
from pathlib import Path
import json,math,sys
p=Path(sys.argv[1]);entries=json.loads((p/'positive.json').read_text())['rows'];nodes={r['id']:r for r in entries}
def factor(n):
 if n%2==0 and n>2:return 2
 for d in range(3,math.isqrt(n)+1,2):
  if n%d==0:return d
 raise ValueError(f'price/edge would require an actual prime {n}')
receipt=[]
for r in entries:
 if r.get('zero'):continue
 w=r['witness']; l,b,c,D,x=r['l'],r['b'],r['c'],int(r['D']),r['X'];z,H,e,M,rate,cs=(w[k] for k in ['z','H','e','scale','rate','costs'])
 K=3**(c+1)*math.prod(x);tail=1-Q(D,2*K)-Q(1,2**100);charges=Q(c*rate+sum(cs),M)+Q(1,max(2097153,min(H,6*z-1)))+Q(8,3*(2**e-2))
 assert 2<=H and 2<=e and charges<tail and min([rate,*cs])* (H-1)>=2*M
 verified=set();needed=set();special=[]; price=0;edge_tests=0
 for k in range(e):
  q=2**k-1
  if q>=z and q not in (23,137,547):needed.add(q)
 for mask in range(1<<len(x)):
  u=[f for pos,f in enumerate(x) if mask>>pos&1]; cost=sum(v for pos,v in enumerate(cs) if mask>>pos&1)
  for j in range(c+2):
   a=math.prod(u)*3**j
   q=2*a-1
   if j and min(b+1,z)<=q<=max(z-1,H) and q%2097152==1:special.append(q)
   if j>c:continue
   k=1
   while q<=max(z-1,H):
    if k and (j or u) and z<=q<=H:
     price+=1
     if (j*rate+cost)*(q-1)<2*M:needed.add(q)
    if k and b<q<z and q not in (23,137,547):
     edge_tests+=1
     target=(l-1,q,c-j,D*2**k,set(x).difference(u)|{q})
     found=[h for h in r['edges'] if (nodes[h]['l'],nodes[h]['b'],nodes[h]['c'],int(nodes[h]['D']),set(nodes[h]['X']))==target]
     if found:assert len(found)==1;verified.add(found[0])
     else:needed.add(q)
    k+=1;q=2*q+1
 assert verified==set(r['edges']) and not special
 divisors=sorted({factor(q) for q in needed});assert all(any(1<d<q and q%d==0 for d in divisors) for q in needed)
 receipt.append(dict(id=r['id'],divisors=divisors,price=price,edge_candidates=edge_tests,edges=r['edges'],distinct_composites=len(needed),
  strict_margin=[str((tail-charges).numerator),str((tail-charges).denominator)]))
print(json.dumps(receipt,indent=2))
