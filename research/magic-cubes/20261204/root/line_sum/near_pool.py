"""Collect all 238 strip-axis groups by their actual rational cube class."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
from sympy import factorint,isprime
from collections import defaultdict,Counter
import json,sys
from near_axis import prepare
from fixed_ratio_selmer import matrix_rank_mod_three
here=Path(__file__).resolve().parent
def upper(fact):
 cols=[p**a for p,a in fact];m=[];d=prod(cols)
 for i,(p,_) in enumerate(fact):
  if p%3!=1:continue
  g=2
  while pow(g,(p-1)//3,p)==1:g+=1
  root=pow(g,(p-1)//3,p);ch={pow(root,t,p):t for t in range(3)}
  r=[0 if k==i else ch[pow(c,(p-1)//3,p)] for k,c in enumerate(cols)];r[i]=-sum(r)%3;m.append(r)
 if d%9 in (0,1,8):
  ch={pow(2,i,9):i%3 for i in range(6)}
  r=[0 if p==3 else ch[(p**a)%9] for p,a in fact]
  if not d%9:r[next(i for i,(p,e) in enumerate(fact) if p==3)]=-sum(r)%3
  m.append(r)
 rk=matrix_rank_mod_three(m);return len(cols)+len(m)-1-2*rk
lines=[l for l in (here/'sum_atlas60000.log').read_text().splitlines() if l.startswith('eight ')]
sr=json.loads((here/'near_seed_ranks.json').read_text())['runs']
groups=defaultdict(lambda: dict(pairs=set(),seeds=[]));factorcache={}
for rec in sr:
 i,t=rec['seed'],rec['transpose'];M,A=prepare(lines[i]);M,A=(list(zip(*M)),list(zip(*A))) if t else (M,A)
 h,j=next((i,j) for i in range(3) for j in range(3) if not M[i][j]);r,s=sorted([i for i in range(3) if i!=h],key=lambda i:A[i][0]);K=int(rec['d'])
 if K not in factorcache:
  ff=sorted((int(p),int(e)) for p,e in factorint(K).items());assert prod(p**e for p,e in ff)==K and all(isprime(p) for p,e in ff)
  d=prod(p**(e%3) for p,e in ff);sc=prod(p**(e//3) for p,e in ff);up=upper([(p,e%3) for p,e in ff if e%3]);factorcache[K]=d,sc,up
 d,sc,up=factorcache[K];g=groups[d];g['upper']=up;assert up>=rec['lower']
 for k in range(3):
  lo,hi=F(M[r][k],sc),F(M[s][k],sc);assert hi**3-lo**3==d;g['pairs'].add((lo,hi))
 g['seeds'].append([i,t,str(K),sc,rec['lower']])
for d,g in groups.items():g['pairs']=[[str(a),str(b)] for a,b in sorted(g['pairs'])]
j=dict(classes=len(groups),groups=groups)
(here/'near_pool.json').write_text(json.dumps(j,separators=(',',':'))+'\n')
(here/'near_pool_targets.in').write_text('\n'.join(map(str,sorted(groups)))+'\n')
print('classes',len(groups),'max basis upper',max(g['upper'] for g in groups.values()),'pool-size histogram',Counter(len(g['pairs']) for g in groups.values()))
