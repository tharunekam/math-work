from itertools import product,combinations
from collections import Counter
V=list(product(range(3),repeat=7)); zero=(0,)*7
norm=lambda x: tuple((a*next((t for t in x if t),1))%3 for a in x)
D=sorted({norm(x) for x in V if x!=zero}); I={x:i for i,x in enumerate(D)}
T=lambda x:norm(tuple((x[i]+(x[i+1] if i<6 else 0))%3 for i in range(7)))
F=[i for i,x in enumerate(D) if not any(x[3:])]; outside=[i for i,x in enumerate(D) if x[6]]
line=lambda i,j: tuple(I[norm(tuple((a+k*b)%3 for a,b in zip(D[i],D[j])))] for k in (1,2))
def cap(s):
 S=set(s);return all(not S.intersection(line(i,j)) for i,j in combinations(s,2))
seen=set(); orbits=[]
for i in outside:
 if i in seen:continue
 O=[i];j=I[T(D[i])]
 while j!=i:O.append(j);j=I[T(D[j])]
 seen.update(O);assert len(O)==9
 if cap(O):orbits.append(O)
quads=[Q for Q in combinations(F,4) if cap(Q) and set(Q)=={I[T(D[i])] for i in Q}]
assert len(orbits)==81 and len(quads)==3
idx={x:i for i,O in enumerate(orbits) for x in O}
tri=set()
for i,j in combinations(range(81),2):
 for x in orbits[i]:
  for y in orbits[j]:
   for z in line(x,y):
    if z in idx and idx[z] not in (i,j):tri.add(tuple(sorted((i,j,idx[z]))))
print('triple count',len(tri))
for k,Q in enumerate(quads):
 assert all(cap(list(Q)+O) for O in orbits)
 bad=[(i,j) for i,j in combinations(range(81),2) if not cap(list(Q)+orbits[i]+orbits[j])]
 print('bad pairs',len(bad))
 with open('/tmp/order9-'+str(k)+'.txt','w') as f:
  f.write(f'{len(bad)} {len(tri)}\n');f.writelines(f'{i} {j}\n' for i,j in bad);f.writelines(f'{i} {j} {l}\n' for i,j,l in sorted(tri))
