"""Certify the anomalous four-cycle rectangle inequality by finite cubic polarization."""
from block import cone,score,polar,plus
from itertools import permutations,combinations_with_replacement,combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
def coeffs(v):
 return [polar(v[i],v[j],v[k]) for i,j,k in combinations_with_replacement(range(5),3)]
def verify(v,depth,key):
 coeff=coeffs(v);t=v[0][0];assert all(x[0]==t for x in v)
 if min(coeff)>=0:
  return [(key,depth,min(coeff))]
 assert depth<24,(v,coeff)
 i,j=max(combinations(range(5),2),key=lambda ij:sum((a-b)**2 for a,b in zip(v[ij[0]],v[ij[1]])))
 twice=[plus(x,x) for x in v];mid=plus(v[i],v[j]);l=twice.copy();r=twice.copy();l[i]=mid;r[j]=mid
 return verify(l,depth+1,key+'0')+verify(r,depth+1,key+'1')
if __name__=='__main__':
 rows=[]
 for p in permutations(range(4)):
  v=cone(p);assert all(set(x[1:])<={0,1} for x in v)
  assert max(sum(x[1:]) for x in v)<=1 or min(sum(x[1:]) for x in v)>=1
  leaves=verify(v,0,'');rows.append(dict(order=p,leaves=leaves))
 print(json.dumps(dict(simplexes=len(rows),leaves=sum(len(x['leaves']) for x in rows),max_depth=max(d for x in rows for k,d,m in x['leaves']),certificates=rows),indent=2))
