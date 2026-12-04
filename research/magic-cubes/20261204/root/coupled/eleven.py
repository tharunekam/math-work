"""Jointly count the full F_11 label mask, all ten other tests and all native necessary cosets."""
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,product as cart
from math import prod
from pathlib import Path
from sympy import Matrix,diag
from combine import comb,constraints
p=Path(__file__).resolve().parent
import sys
sys.path.insert(0,str(p.parent/'line_sum'))
from product import add
from near_axis import reduce_pt
src=p.parents[1]/'w14_constructive/triad26'
T=[];shifts=[];idx=[];rr=[];forms=[];info=[]
for r in (7,9,10):
 b=json.loads((src/f'base{r}.json').read_text());d=int(b['D'])
 E=[None]+[(x,y) for x in range(11) for y in range(11) if not (y*y-x**3+432*d*d)%11]
 assert len(E)==12
 for Q in E[1:]:
  ess=[None]
  for n in range(1,12):ess.append(add(ess[-1],Q,11))
  if len(set(ess))==12:break
 assert set(ess)==set(E);f=[ess.index(reduce_pt(tuple(map(F,P)),11)) for P in b['ordinary']]
 def pair(P):
  if P is None:return (10,1)
  A,B=(36*d+P[1])%11,(36*d-P[1])%11
  assert A or B
  return A,B
 rr.append([pair(P) for P in ess]);forms.append(Matrix([f]));info.append(dict(rank=r,gen=Q,ordinary_labels=f))
 j=json.loads((src/f'local{r}.json').read_text());U=Matrix([[int(t) for t in row.split(',')] for row in (src/f'gram{r}.log').read_text().splitlines()[0].strip('[]').split(';')])
 K=Matrix(j['kernel']);T.append(U*K.T);idx.append(j['order'])
 shifts.append([U*Matrix(x) for x in (j['representatives'] if r==7 else [j['coset']])])
rr_ok=[]
for t in cart(range(12),repeat=3):
 P=[rr[i][u] for i,u in enumerate(t)]
 if (prod(x for x,y in P)-prod(y for x,y in P))%11==0:rr_ok.append(t)
D=diag(*T);L=diag(*forms);V=[[int(x) for x in row] for row in (L*D).tolist()]
g=json.loads((p/'triad_image.json').read_text());old=json.loads((p/'conditioned_counts.json').read_text())
res=[]
for ic,z in enumerate(cart(*shifts)):
 a=Matrix.vstack(*z);bias=[int(s) for s in L*a];pre={}
 for o in g['obstructions']:
  m=o['m'];R,Y=constraints(o);R=Matrix(R)
  pre[o['p'],m]=([[int(x%m) for x in row] for row in (R*D).tolist()],[[int((x-b)%m) for x,b in zip(y,R*a)] for y in Y])
 def reduced(m,t):
  R=[];Y=[];den=1
  for row,b,target in zip(V,bias,t):
   z=target-b
   if m==2:
    if any(x%2 for x in row):den*=2
    elif all(x%4==0 for x in row):
     if z%4:return None
     continue
    else:
     if z%2:return None
     row=[x//2 for x in row];z//=2
   if all(x%m==0 for x in row):
    if z%m:return None
    continue
   R.append(tuple(x%m for x in row));Y.append(z%m)
  return tuple(R),tuple(Y),den
 @lru_cache(None)
 def together(m,R,Y,q):
  ob=[o for o in g['obstructions'] if o['m']==m];ans=F(0)
  def fn(o):return ([list(row) for row in R],[list(Y)]) if o['p']==11 else pre[o['p'],m]
  extra={'p':11,'m':m}
  for n in range(len(ob)+1):
   for S in combinations(ob,n):
    k,r,nd=comb([*S,extra],m,fn);ans+=(-1)**n*F(k,m**r)
  return ans/q
 f=F(0);alone=F(0);cells=0
 for t in rr_ok:
  a2,a3=reduced(2,t),reduced(3,t)
  if a2 is None or a3 is None:continue
  cells+=1
  # The retained label rows are nonzero and supported on disjoint axes.
  alone+=F(1,a2[2]*2**len(a2[0])*3**len(a3[0]))
  f+=together(2,*a2)*together(3,*a3)
 ds=old['nine_cosets'][ic]['densities'];f*=F(ds['5']['density'])*F(ds['7']['density'])
 res.append(dict(native_coset=ic,p11_label_cells=cells,p11_only=str(alone),all_conditions=str(f)))
q=sum(F(x['all_conditions']) for x in res)/prod(idx)
assert all(F(x['all_conditions'])<=F(x['p11_only']) for x in res)
j=dict(p=11,rank_axes=info,compatible_projective_labels=len(rr_ok),all_labels=1728,old_cosets=res,conditioned_p11_only=str(sum(F(x['p11_only']) for x in res)/9),total_density=str(q),relative_to_native=str(q*F(prod(idx),9)))
(p/'eleven_counts.json').write_text(json.dumps(j,indent=2)+'\n');print('compatible labels',len(rr_ok),'after old',j['conditioned_p11_only'],'all',q,'native relative',j['relative_to_native'])
