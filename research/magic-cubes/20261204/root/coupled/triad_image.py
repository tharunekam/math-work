"""Necessary coupled coefficient cosets from the three full rational MW images.
Positive affine triples have homogeneous projective ratio product one at all good primes.
"""
from fractions import Fraction as F
from pathlib import Path
from math import gcd,prod
from itertools import product
from collections import Counter
from sympy import primerange,primitive_root
import json,sys,hashlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'line_sum'))
from product import add,neg,all_points
from near_axis import reduce_pt
ranks=[7,9,10]
src=here.parents[1]/'w14_constructive/triad26'
models=[json.loads((src/f'base{r}.json').read_text()) for r in ranks]
D=[int(j['D']) for j in models];G=[[tuple(map(F,P)) for P in j['ordinary']] for j in models]
assert [len(B) for B in G]==ranks and all(y*y==x**3-432*d*d for d,gen in zip(D,G) for x,y in gen)
def ratio(P,d,p):
 if P is None:return p-1
 y=P[1];den=(36*d-y)%p
 return (36*d+y)*pow(den,-1,p)%p if den else p # sentinel p = infinity
def key(P):return (-1,-1) if P is None else P
def mul(P,n,p):
 a=None
 while n:
  if n&1:a=add(a,P,p)
  P=add(P,P,p);n//=2
 return a
def build(d,g,p,m,logs):
 Q=all_points(g,p);H=all_points([mul(P,m,p) for P in g],p);unseen=set(Q);labels={};cos=[];reps=[]
 while unseen:
  R=min(unseen,key=key);reps.append(R);c={add(R,P,p) for P in H}
  assert c<=unseen;unseen-=c;i=len(cos);labels.update({P:i for P in c})
  S={ratio(P,d,p) for P in c};mask=sum(1<<logs[x] for x in S if 0<x<p);inv=sum(1<<((-logs[x])%(p-1)) for x in S if 0<x<p);cos.append((0 in S,p in S,mask,inv))
 table=[[labels[add(P,R,p)] for R in reps] for P in reps]
 assert len(Q)==len(H)*len(reps)
 return cos,dict(image_order=len(Q),m_image_order=len(H),generator_labels=[labels[P] for P in g],addition_table=table)
def mix(A,B,p):
 e=p-1;mask=(1<<e)-1;a,b=A[2],B[2];w=0
 if a.bit_count()>b.bit_count():a,b=b,a
 while a:
  j=(a&-a).bit_length()-1;a&=a-1;w|=((b<<j)|(b>>(e-j)))&mask
  if w==mask:break
 return w
def coupled(C,p):
 bad=[];regular=total=0;boundary=0
 for i,A in enumerate(C[0]):
  for j,B in enumerate(C[1]):
   ab=mix(A,B,p)
   for k,T in enumerate(C[2]):
    # A vanishing numerator and a vanishing denominator must occur in
    # different factors: no projective point is simultaneously zero and infinity.
    wild=(A[0] and (B[1] or T[1])) or (B[0] and (A[1] or T[1])) or (T[0] and (A[1] or B[1]))
    reg=bool(ab&T[3]);regular+=reg;boundary+=bool(wild and not reg);total+=1
    if not(reg or wild):bad.append([i,j,k])
 return total,regular,boundary,bad
def controls(p,logs):
 def ordinary(a,b):
  d=a**3+b**3;return d,(F(12*d,a+b),F(36*d*(a-b),a+b))
 count=0
 for a,b,c in [(1,2,3),(p,1,2)]:
  ds,pts=zip(*(ordinary(x,y) for x,y in [(a,b),(b,c),(c,a)]))
  if any(d%p==0 for d in ds):continue
  vals=[ratio(reduce_pt(P,p),d,p) for d,P in zip(ds,pts)]
  want=[x*pow(y,-1,p)%p if y%p else p for x,y in [(a,b),(b,c),(c,a)]]
  assert vals==want
  inp=[[(x==0,x==p,0 if x in (0,p) else 1<<logs[x],0 if x in (0,p) else 1<<((-logs[x])%(p-1)))] for x in vals]
  assert not coupled(inp,p)[-1];count+=1
 return count
ps=[int(p) for p in primerange(5,int(sys.argv[1])+1) if all(d%int(p) for d in D)]
mods=[2,3,5,7];allstats=[];ob=[];ctrl=0
for p in ps:
 z=int(primitive_root(p));logs={pow(z,e,p):e for e in range(p-1)};assert len(logs)==p-1;gs=[[reduce_pt(P,p) for P in b] for b in G];ctrl+=controls(p,logs)
 for m in mods:
  Cs=[];details=[]
  for d,g in zip(D,gs):
   c,det=build(d,g,p,m,logs);Cs.append(c);details.append(det)
  total,reg,bd,bad=coupled(Cs,p)
  allstats.append([p,m,total,reg,bd,len(bad)])
  if bad:ob.append(dict(p=p,m=m,primitive_root=z,axes=details,total=total,passing=total-len(bad),forbidden=bad))
mins={m:min((F(o['passing'],o['total']),o['p']) for o in ob if o['m']==m) if any(o['m']==m for o in ob) else (F(1),None) for m in mods}
density=prod(t[0] for t in mins.values())
J=dict(scope='Full rational reduction-image necessary condition for the rank-7/9/10 original-row surface. A passing coefficient class is not an exact point.',classes=D,primes=ps,moduli=mods,controls=ctrl,checks=allstats,obstructions=ob,best={m:[str(a),p] for m,(a,p) in mins.items()},crt_upper_density=str(density),empty=[(a,b) for a,b,total,reg,bnd,bad in allstats if bad==total])
(here/'triad_image.json').write_text(json.dumps(J,separators=(',',':'))+'\n');print('good_primes',len(ps),'tests',len(allstats),'constraining',len(ob),'controls',ctrl,'empty',J['empty'],'best',J['best'],'CRT',str(density))
