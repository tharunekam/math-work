"""Replay the new full even tuple using separately expanded matchings and a direct
full orientation enumeration; no use of generator covered-set state."""
import runpy,json
from itertools import product
from fractions import Fraction
m=runpy.run_path('run16b-pair-split-orientation.py');C=m['C'];opts=m['opts'];verify=m['verify']
rows=json.load(open('run16b-pair-split-census-0-14.json'));new=[r for r in rows if r['covered']==r['count']];assert len(new)==1
r=new[0];p=r['parity'];u=tuple(r['U']);assert p==0 and u==(11,17,19,23,29,31)
T=tuple(q for q in u if q in {7,13,19,23,29});S=[(tuple(z['free']),{tuple(v['loss']):Fraction(v['survive'],v['N']) for v in z['rows']}) for z in r['records']];mins=[]
for b,c in [(0,3)]:
 for sc in product(*(sorted(C[q,b,c]) for q in T)):
  vals=[]
  for f,table in S:
   ix=[i for i,q in enumerate(T) if q not in f];allowed=set()
   for side in (0,1):allowed.update(product(*(opts[sc[i][side]] for i in ix)))
   vals.extend(table[l] for l in allowed&table.keys())
  assert vals and max(vals)>0;mins.append(max(vals))
assert len(mins)==r['count']==105
n=sum(verify(z) for z in r['records']);assert n==r['rows']==8
print('NEW FULL COVERAGE',u,'orientations',len(mins),'min adaptive margin',min(mins),'loss rows',n,'allocation endpoints',n*32768)
# the second fixed-choice record alone is sufficient; check it independently for every orientation.
f,table=S[1];ix=[i for i,q in enumerate(T) if q not in f];fixed=[]
for sc in product(*(sorted(C[q,0,3]) for q in T)):
 allowed=set()
 for side in (0,1):allowed.update(product(*(opts[sc[i][side]] for i in ix)))
 fixed.append(max(table[l] for l in allowed&table.keys()))
assert min(fixed)==Fraction(22072848,80494199929)>0
print('FIXED CHOICE',f,'min',min(fixed))
