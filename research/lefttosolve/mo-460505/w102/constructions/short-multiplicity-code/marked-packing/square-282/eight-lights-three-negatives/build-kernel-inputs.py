import sys,json
from pathlib import Path
n=int(sys.argv[1]);L=json.load(open('templates-282.json'));F=json.load(open('three-negative-form-roster.json'))
with open(f'kernel-{n}.txt','w') as out:
 for f in F:
  if f['core_dimension']!=n:continue
  c=f['coordinates'];k=f['layout'];b=L[k]['blocks'];print(k,f['mask'],len(c[0]),*[int(d in f['physical']) for d in (5,6,7)],file=out)
  for row in b:print(*row,file=out)
  print(*(sum(3**i*v for i,v in enumerate(col)) for col in zip(*c)),file=out)
