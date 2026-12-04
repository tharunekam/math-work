"""Deterministic rational reconstruction attempt in surviving coupled classes."""
import sys,json,hashlib,random
from pathlib import Path
from fractions import Fraction as F
from math import prod
from sympy import Matrix
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'line_sum'))
from product import add,neg,exact_at
from near_axis import reduce_pt
src=here.parents[1]/'w14_constructive/triad26'
j=json.loads((here/'triad_image.json').read_text());j11=json.loads((here/'eleven_counts.json').read_text())
groups=[];rng=random.Random(260914)
for r in (7,9,10):
 z=json.loads((src/f'local{r}.json').read_text());fg=json.loads((src/f'base{r}.json').read_text())
 def mat(s):return Matrix([[int(k) for k in w.split(',')] for w in s.strip('[]').split(';')])
 U,Q=map(mat,(src/f'gram{r}.log').read_text().splitlines()[:2]);H=Matrix(z['kernel']).T;R=z['representatives'] if r==7 else [z['coset']]
 groups.append(dict(r=r,U=U.tolist(),Q=Q.tolist(),H=H.tolist(),R=R,D=int(fg['D']),G=[tuple(map(F,P)) for P in fg['ordinary']]))
def mv(m,v):return [int(sum(a*b for a,b in zip(row,v))) for row in m]
def dp(x,y):return sum(a*b for a,b in zip(x,y))
# Precompute accepted masks and finite-group coefficient actions from the earlier receipts.
obs=[]
for z in j['obstructions']:
 axes=[]
 for ax in z['axes']:
  table=ax['addition_table'];m=z['m'];new=[]
  for c in ax['generator_labels']:
   pp=[0]
   for i in range(1,m):pp.append(table[pp[-1]][c])
   new.append(pp)
  axes.append((table,new))
 obs.append((z['m'],axes,set(map(tuple,z['forbidden']))))
def okay(vs):
 for m,axes,bad in obs:
  out=[]
  for v,(t,mp) in zip(vs,axes):
   a=0
   for x,s in zip(v,mp):a=t[a][s[x%m]]
   out.append(a)
  if tuple(out) in bad:return False
 return True
# Prime 11 has a full order-12 label on each of the three curves.
labs=[ax['ordinary_labels'] for ax in j11['rank_axes']];rr=[]
for g,ax in zip(groups,j11['rank_axes']):
 Q=tuple(ax['gen']);pts=[None]
 for i in range(11):pts.append(add(pts[-1],Q,11))
 rr.append([(10,1) if P is None else ((36*g['D']+P[1])%11,(36*g['D']-P[1])%11) for P in pts])
def p11(vs):
 rats=[tab[dp(v,f)%12] for tab,v,f in zip(rr,vs,labs)]
 return (prod(t[0] for t in rats)-prod(t[1] for t in rats))%11==0
# Each axis uses an independently randomized, short native-lattice displacement.
# Keep exact MP arithmetic for the lowest combined height among coupled survivors.
pre=[]
for g in groups:
 arr=[]
 for i in range(850):
  base=rng.choice(g['R']);n=[rng.randrange(-2,3) for _ in range(g['r'])];q=[a+b for a,b in zip(mv(g['H'],n),base)]
  v=mv(g['U'],q);he=dp(q,mv(g['Q'],q));arr.append((he,v,q))
 pre.append(arr)
survs=[];attempts=35000;postheight=0
for i in range(attempts):
 t=[rng.choice(a) for a in pre];vs=[w[1] for w in t]
 if sum(w[0]>h*10**6 for w,h in zip(t,(700,320,320)))<2:continue
 postheight+=1
 if p11(vs) and okay(vs):survs.append(t)
survs.sort(key=lambda t:sum(x[0] for x in t))
def fast(P,n,p):
 if n<0:return fast(neg(P,p),-n,p)
 S=None
 while n:
  if n%2:S=add(P,S,p)
  P=add(P,P,p);n//=2
 return S
def probe(t,p):
 vals=[];orient=[]
 for g,(_,v,_) in zip(groups,t):
  d=g['D'];assert d%p
  P=None
  for x,G in zip(v,g['G']):P=add(P,fast(reduce_pt(G,p),x,p),p)
  vals.append((p-1,1) if P is None else ((36*d+P[1])%p,(36*d-P[1])%p))
 return (prod(x for x,y in vals)-prod(y for x,y in vals))%p
mismatch=[]
for t in survs:
 bad=next(((p,h) for p in [307,311,313,317,331,337,347,349,353,359] if (h:=probe(t,p))),None)
 mismatch.append(bad)
# Construct one actual point on every curve over Q, confirm all individual equations
# and check its projective ratios exactly. Store compact digests instead of huge integers.
def hashF(q):
 a=q.numerator;b=q.denominator
 def signed(n):return (b'-' if n<0 else b'+')+abs(n).to_bytes(max(1,(abs(n).bit_length()+7)//8),'big')
 return hashlib.sha256(signed(a)+b'/'+signed(b)).hexdigest()
def reconstruct(t):
 ratios=[];details=[]
 for g,(he,v,q) in zip(groups,t):
  P=exact_at(g['G'],v)
  if P is None or P[0]==0:return dict(outcome='not affine')
  x,y=P;d=g['D'];u=(36*d+y)/(6*x);w=(36*d-y)/(6*x);assert u**3+w**3==d
  ratios.append(u/w);details.append(dict(class_d=str(d),native_vector=q,ordinary_vector=v,height_form=str(he),positive=u>0 and w>0,pair_sha256=[hashF(u),hashF(w)],max_bits=max(z.bit_length() for a in [u,w] for z in [abs(a.numerator),a.denominator])))
 return dict(points=details,ratio_product_one=prod(ratios)==1,all_positive=all(a['positive'] for a in details))
rec=reconstruct(survs[0]) if survs else None
positive_control=None
for k,t in enumerate(survs):
 q=reconstruct(t)
 if q.get('all_positive'):
  positive_control=dict(sample_rank_by_height=k,points=q,first_fresh_mismatch=mismatch[k]);break
R=dict(seed=260914,sample_per_axis=850,attempts=attempts,past_at_least_two_old_bounds=postheight,passing_recorded_filters=len(survs),fresh_prime_failed=sum(bool(z) for z in mismatch),fresh_prime_checks=mismatch,example=rec,positive_control=positive_control,complete_rational_rows=[])
# A survivor of every fresh prime might still be unequal: always reconstruct before claiming.
for t,b in zip(survs,mismatch):
 if b is None:
  z=reconstruct(t)
  if z.get('ratio_product_one') and z.get('all_positive'):R['complete_rational_rows'].append(z)
(here/'survivor.json').write_text(json.dumps(R,indent=2)+'\n')
print(attempts,postheight,len(survs),R['fresh_prime_failed'],len(R['complete_rational_rows']),[a['max_bits'] for a in rec.get('points',[])])
