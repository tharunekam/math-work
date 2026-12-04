"""Select distinct locally admissible cyclic directions before taking large odd multiples."""
from ast import literal_eval
from fractions import Fraction as F
from pathlib import Path
from math import gcd
import gzip,json
h=Path(__file__).resolve().parent;src=h.parent/'triad26'
ds={9:349043376293530,10:137006962414679910}
def collect(r):
 d=ds[r];m=[[int(x) for x in l.split(',')] for l in (src/f'gram{r}.log').read_text().splitlines()[1].strip('[]').split(';')]
 candidates=[]
 with gzip.open(src/f'eligible{r}_160.points.gz','rt') as f:
  for s in f:
   if s.startswith('STATS'):break
   arr,vec=s.split('[',1);q=list(map(int,arr.split()));c=tuple(q[6]*int(v) for v in literal_eval('['+vec))
   norm=sum(a*m[i][j]*b for i,a in enumerate(c) for j,b in enumerate(c));assert 0<norm<=160*10**6
   a,b=F(q[0],q[1]),F(q[2],q[3]);assert a>b and a**3+b**3==d
   x=12*d/(a+b);y=36*d*(a-b)/(a+b);assert y*y==x**3-432*d*d
   z=gcd(*c);prim=tuple(v//z for v in c);prim=tuple(-v for v in prim) if next(v for v in prim if v)<0 else prim
   candidates.append((norm,c,prim,x,y))
 old=set();rows=[]
 for n,c,key,x,y in sorted(candidates):
  if key in old:continue
  old.add(key);rows.append([n,c,x,y])
  if len(rows)==96:break
 assert len(rows)==96 and min(q[0] for q in rows)*11**2>320*10**6
 with (h/f'seeds{r}.tsv').open('w') as f:
  for n,c,x,y in rows:print(n,x,y,*c,file=f)
 print('rank',r,'rays',len(rows),'minimum native seed quadratic form',rows[0][0],'maximum',rows[-1][0],'all eligible positive seed directions')
if __name__=='__main__':
 for r in (9,10):collect(r)
