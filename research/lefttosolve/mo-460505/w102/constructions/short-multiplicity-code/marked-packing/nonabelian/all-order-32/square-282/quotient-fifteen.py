from pathlib import Path
from itertools import product,permutations,combinations
from collections import Counter
import json
import numpy as np
C=json.loads(Path('fifteen-arrays.json').read_text())
S=np.array([[(v//3**j)%3 for j in range(6)]for v in C[0][2]],dtype=np.int16)
pows=3**np.arange(6);targets=[set(q[2])for q in C];ids={int(v):i for i,v in enumerate(S@pows)}
end=sorted((a,b,c,d) for a,b,c,d in product(range(3),repeat=4)if (a*d-c*b)%3)
autos=[];images=set()
for p in permutations(range(4)):
 for sign in product((1,2),repeat=3):
  V=(S[:,p]*np.array([1,*sign]))%3;norm=V[:,0].copy();B=V*norm[:,None]%3
  for A in end:
   T=S[:,4:]@np.array(A).reshape(2,2)*norm[:,None]%3
   U=np.column_stack((B,T))@pows;Y=set(U)
   for i,T in enumerate(targets):
    if Y==T:images.add(i)
   if Y==targets[0]:autos.append(tuple(ids[int(v)] for v in U))
orbits={}
for I in combinations(range(15),4):
 a=min(tuple(sorted(p[i]for i in I))for p in autos);orbits.setdefault(a,0);orbits[a]+=1
print('types reached',sorted(images),'automorphisms',len(set(autos)),'maxima orbits',len(orbits),Counter(orbits.values()))
assert len(images)==6
Path('four-max-orbits.json').write_text(json.dumps([[list(a),v]for a,v in orbits.items()],separators=(',',':'))+'\n')
