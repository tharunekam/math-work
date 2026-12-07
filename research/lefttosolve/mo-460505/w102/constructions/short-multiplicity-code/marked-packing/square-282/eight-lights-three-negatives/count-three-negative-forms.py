from pathlib import Path
from collections import Counter
import json,runpy
lib=runpy.run_path('signed-layout-algebra.py')
layouts=json.load(open('templates-282.json'))
hist=Counter(); masks=0;cases=[]
for f in layouts:
 for j,C in enumerate(lib['delta'](f['blocks'],f['ncore'])):
  k,n=C.shape
  P=C[:,:12];S=P@P.T%3
  part,rad=lib['orth'](S);d=len(part);disc=sum(x[0]==2 for x in part)%2
  if d<3:continue
  masks+=1
  # A d-dimensional nonsingular ternary space with a 3-space of positive
  # discriminant leaves a complement of dimension d-3 and the original discriminant.
  m=d-3
  if not m and disc:continue
  w=(m-1)//2 if m%2 else m//2-int(disc!=(m//2)%2)
  maxdim=k-d+3+w
  # Nonadjacent disjoint three-spaces force core rank at least six. If all
  # three opposite double planes intersect, two distinct ones still force five.
  minimum=5 if f['opposite_shared']==3 else 6
  feasible=[v for v in range(minimum,min(7,k,maxdim)+1)]
  hist[(k,d,disc,tuple(feasible))]+=1
  if feasible:
   cases.append(dict(layout=f['id'],mask=j,core_dimension=k,rank=d,disc=disc,physical=feasible,coordinates=C.tolist()))
Path('three-negative-form-roster.json').write_text(json.dumps(cases,separators=(',',':'))+'\n')
print('total usable sign patterns',masks,'isometry-admissible',len(cases))
print('per feasible physical dimensions',Counter(tuple(x['physical']) for x in cases))
print('per shared axes',Counter(layouts[x['layout']]['opposite_shared'] for x in cases))
for shape,count in sorted(hist.items()):print(shape,count)
