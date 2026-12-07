"""Normalize the covariance form, preserving the original coordinate labels by an explicit isometry."""
import json,itertools,sys
from pathlib import Path
import numpy as np
from collections import Counter
lib=__import__('runpy').run_path('signed-layout-algebra.py');g=lib['gauss']
L=json.load(open('templates-282.json'));rows=json.load(open('three-negative-form-roster.json'))
records=[]
for r in rows:
 if r['core_dimension']!=10:continue
 C=np.array(r['coordinates'],dtype=np.int16);S=(C[:,:12]@C[:,:12].T)%3
 diag,rad=lib['orth'](S);one=[b for d,b in diag if d==1];two=[b for d,b in diag if d==2]
 while len(two)>=2:
  x=two.pop();y=two.pop();one.extend([(x+y)%3,(x-y)%3])
 std=np.array(one+two+list(rad));target=np.zeros((10,10),dtype=np.int16)
 vals=[1]*len(one)+[2]*len(two)+[0]*len(rad)
 np.fill_diagonal(target,vals)
 assert sum(x!=0 for x in vals)==r['rank'] and np.array_equal(std@S@std.T%3,target) and len(g(std)[1])==10
 X=std@C%3;cv=(X.T@(3**np.arange(10))).tolist()
 records.append(dict(layout=r['layout'],mask=r['mask'],s=r['rank'],disc=1+len(two),basis=std.tolist(),coordinates=cv))
Path('standard-ten-models.json').write_text(json.dumps(records,separators=(',',':'))+'\n')
with open('standard-ten.txt','w') as out:
 for r in records:
  b=L[r['layout']]['blocks'];print(r['layout'],r['mask'],len(r['coordinates']),r['s'],r['disc'],file=out)
  for B in b:print(*B,file=out)
  print(*r['coordinates'],file=out)
print(Counter((r['s'],r['disc']) for r in records))
