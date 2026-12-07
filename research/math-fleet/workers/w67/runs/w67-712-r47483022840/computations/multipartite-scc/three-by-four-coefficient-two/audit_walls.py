"""Audit the exact initial wall subdivision independently using fractions."""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial
from pathlib import Path
import json
p=Path(__file__).resolve().parent
cases=json.loads((p/'four.json').read_bytes())
def cells(n,masks):
 out=[]
 def cut(simplex,weight,k):
  if k==len(masks):
   out.append((simplex,weight));return
  m=masks[k];values=[1-sum(v[j]for j in range(n)if m>>j&1)for v in simplex]
  pos=[i for i,v in enumerate(values)if v>0];neg=[i for i,v in enumerate(values)if v<0]
  if not pos or not neg:cut(simplex,weight,k+1);return
  i,j=pos[0],neg[0];lam=-values[j]/(values[i]-values[j]);assert 0<lam<1
  middle=tuple(lam*a+(1-lam)*b for a,b in zip(simplex[i],simplex[j]))
  a=list(simplex);b=list(simplex);a[i]=middle;b[j]=middle
  cut(a,weight*lam,k);cut(b,weight*(1-lam),k)
 for order in permutations(range(n)):
  point=[Q(0)]*n;s=[tuple(point)]
  for i in order:point[i]=1;s.append(tuple(point))
  cut(s,Q(1,factorial(n)),0)
 assert sum(w for _,w in out)==1
 for simplex,weight in out:
  assert weight>0
  for m in masks:
   residuals=[1-sum(v[j]for j in range(n)if m>>j&1)for v in simplex]
   assert min(residuals)>=0 or max(residuals)<=0
 return len(out)
result=[]
for case in cases:
 l=cells(3,case['right']);r=cells(4,case['left']);result.append(dict(code=case['code'],left_simplexes=l,right_simplexes=r,root_products=l*r,left_volume='1',right_volume='1'))
print(json.dumps(result,sort_keys=True))
