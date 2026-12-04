"""Necessary local conditions on three *original-row pair-sum* cube classes."""
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement,product
from pathlib import Path
from math import gcd
import json
from sympy import factorint
here=Path(__file__).resolve().parent
# Elkies--Rogers, arXiv:math/0403116, numerical tables in section 5.
er={19:2,657:3,21691:4,489489:5,9902523:6,1144421889:7,1683200989470:8,349043376293530:9,137006962414679910:10,13293998056584952174157235:11,34706:4,763002:5,24565833:6,23381862574950:8}
ranks=er|{int(g['d']):g['rank'] for g in json.loads((here/'selected_groups.json').read_text())}
D=max(ranks)
@cache
def support(d):return frozenset(int(k) for k,v in factorint(d).items() if v%3)
def shared(ds):
 for i,j,k in [(0,1,2),(1,2,0),(0,2,1)]:
  for p in sorted(support(ds[i])&support(ds[j])):
   if p==2:continue
   if ds[k]%p==0:return dict(common_odd_prime=p)
   q=9 if p==3 else p
   z=(2*pow(ds[k],-1,q))%q
   if (z not in (1,8) if p==3 else pow(z,(p-1)//gcd(3,p-1),p)!=1):
    return dict(third_class_not_twice_a_unit_cube=p,paired_indices=[i,j])
 return None
@cache
def hist(q):return frozenset(pow(x,3,q) for x in range(q))
@cache
def cid(q,d):return tuple(sorted(set((d*x)%q for x in hist(q))))
@cache
def locally_possible(q,p,A,B,C):
 s=hist(q);A=set(A);B=set(B);C=set(C)
 for x,y in product(s,repeat=2):
  if (x+y)%q not in A:continue
  for z in s:
   if (x%p or y%p or z%p) and (y+z)%q in B and (z+x)%q in C:return True
 return False
def screen(ds):
 reason=shared(ds)
 if reason:return reason
 for p,q in ((2,64),(3,81),(7,49),(13,13),(19,19),(31,31),(37,37),(61,61),(73,73)):
  A,B,C=sorted(cid(q,d%q) for d in ds)
  if not locally_possible(q,p,A,B,C):return dict(no_primitive_residue_mod=q)
 return None
rows=[]
for ds in combinations_with_replacement(sorted(ranks),3):
 r=screen(ds);rows.append(dict(classes=ds,total_rank=sum(ranks[d] for d in ds),excluded=r))
rows.sort(key=lambda e:(-e['total_rank'],e['classes']))
# Controls: all twelve actual third classes obtained from two E_D pairs.
control=[]
for rec in json.loads((here/'rank22_third.json').read_text()):
 h=int(rec['d'])
 for p in support(D):
  if p==2:continue
  assert h%p
  if p==3:assert 2*pow(h,-1,9)%9 in (1,8)
  else:assert pow(2*pow(h,-1,p),(p-1)//gcd(3,p-1),p)==1
 for p,q in ((2,64),(3,81),(7,49),(13,13),(19,19),(31,31),(37,37),(61,61),(73,73)):
  assert locally_possible(q,p,*sorted(cid(q,d%q) for d in (D,D,h)))
 control.append(str(h))
out=dict(source='https://arxiv.org/pdf/math/0403116, section 5, rank tables; plus selected_groups.json',ranks=ranks,scope='Every exclusion is necessary at arbitrary rational height. Passing is not global or everywhere-local solubility.',moduli=[64,81,49,13,19,31,37,61,73],verified_controls=control,total=len(rows),passing=sum(r['excluded'] is None for r in rows),best_passing=next(r['total_rank'] for r in rows if not r['excluded']),rows=rows)
(here/'twist_screen.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['total'],out['passing'],out['best_passing'],[r for r in rows if not r['excluded']][:3])
