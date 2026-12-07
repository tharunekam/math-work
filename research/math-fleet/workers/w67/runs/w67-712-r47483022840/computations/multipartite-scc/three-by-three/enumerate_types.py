from itertools import permutations,combinations,product
from collections import Counter
import json
S=list(permutations(range(3)));tris=list(combinations(range(6),3));classes=Counter();cases=[];scc0=0;twins=Counter()
for m in range(512):
 def arc(i,j):return (m>>(3*i+j))&1
 row=[sum(1<<(3+j) for j in range(3)if arc(i,j))for i in range(3)]+[sum(1<<i for i in range(3)if not arc(i,j))for j in range(3)]
 reach=[r|1<<i for i,r in enumerate(row)]
 for k in range(6):
  for i in range(6):
   if reach[i]>>k&1:reach[i]|=reach[k]
 if reach!=[63]*6:continue
 scc0+=1
 if len(set(row[:3]))!=3 or len(set(row[3:]))!=3:
  dims=(len(set(row[:3])),len(set(row[3:])))
  assert dims==(2,2);twins[str(dims)]+=1
  continue
 orbit=[]
 for p,q in product(S,S):
  orbit.append(sum(arc(p[i],q[j])<<(3*i+j)for i in range(3)for j in range(3)))
  orbit.append(sum((1-arc(q[j],p[i]))<<(3*i+j)for i in range(3)for j in range(3)))
 key=min(orbit);classes[key]+=1
 if key!=m:continue
 squares=[]
 for a,b in combinations(range(3),2):
  for i,j in combinations(range(3),2):
   if arc(a,i)==arc(b,j)!=arc(a,j)==arc(b,i):
    square=(a,b,i+3,j+3)
    squares.append([tris.index(t)for t in combinations(square,3)])
 covers={frozenset(p)for p in product(*squares)}
 minima=sorted([sorted(p)for p in covers if not any(q<p for q in covers)])
 cases.append(dict(matrix=m,rows=row,squares=squares,mincovers=minima))
out=dict(strong=scc0,twin_reductions=dict(twins),reduced=sum(classes.values()),orbits=dict(classes),triangles=tris,cases=cases)
print(json.dumps(out))
