"""Cubic-character necessary conditions for an integral point on the split norm-form cover."""
from pathlib import Path
from itertools import product
from ast import literal_eval
from collections import Counter
h=Path(__file__).resolve().parent
def compute():
 rows=[literal_eval(l[5:]) for l in (h/'perp_nine_norms.log').read_text().splitlines() if l.startswith('CHAR ')]
 assert len(rows)==7
 sols=[];ct=Counter()
 for js in product(range(3),repeat=7):
  fixed=[0]+[2*i+j for i,j in enumerate(js) if j]
  filt=[]
  for i,(p,roots,tg,vals) in enumerate(rows):
   j=js[i];j1=(j+1)%3;j2=(j+2)%3
   ds=[v[j1]-v[j2] for v in vals]
   target=(tg[j]-sum(ds[k] for k in fixed))%3;filt.append((ds[-4:],target))
  for vv in product((-1,0,1),repeat=4):
   k=0
   for a,b in filt:
    if sum(i*j for i,j in zip(a,vv))%3!=b:break
    k+=1
   ct[k]+=1
   if k==7:sols.append([list(js),list(vv)])
 print('filtered',sum(ct.values()),'by seven split prime unit-ratio tests',dict(sorted(ct.items())),'survivors',len(sols))
 (h/'perp_nine_filtered.gp').write_text('survivors='+str(sols)+';\n')
if __name__=='__main__':compute()
