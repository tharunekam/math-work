import json,collections
from pathlib import Path
import sympy as sp
z=sp.symbols('z')
lines=json.loads(Path('q6lines.json').read_text())
out=[]
for i,item in enumerate(lines):
 b=item['b']
 piv=[next(k for k,x in enumerate(r) if x) for r in b]
 f=next(k for k in range(5) if k not in piv)
 q=[0]*5;q[f]=z
 for k,r in zip(piv,b):q[k]=-(r[f]*z+r[5])/sp.Integer(r[k])
 t,c,X,Y,H=q
 gram=sp.Poly(sp.expand(H*(t-c*c)-t*X*X-Y*Y+2*c*X*Y),z)
 if gram.is_zero:continue
 def put(a):return [int(v) for v in reversed(a.all_coeffs())]
 for fac,n in gram.clear_denoms(convert=True)[1].factor_list()[1]:
  for interval,exp in fac.intervals(eps=sp.Rational(1,100000)):
   a,d=interval;test=(a+d)/2
   # All equality/positivity decisions are exact at real roots. Refine as needed.
   def sign(poly):
    p=sp.Poly(poly,z,domain=sp.QQ).rem(fac)
    if p.is_zero:return 0
    if a==d:return int(sp.sign(p.eval(a)))
    lo,hi=a,d
    while p.count_roots(lo,hi):
     lo,hi=sp.polys.polytools.refine_root(fac,lo,hi,steps=5)
    return int(sp.sign(p.eval((lo+hi)/2)))
   if sign(t)<=0 or sign(H)<=0 or sign(t-c*c)<0 or sign(H-X*X)<0 or sign(t*H-Y*Y)<0:continue
   if sign(t-c*c)==0 and sign(H-X*X)==0:continue
   vals=[sp.Integer(1),sp.Integer(4),t,4*t]+[H+s*s+t*v*v-2*s*X+2*v*Y-2*s*v*c for s in [-1,0,1] for v in [-1,0,1]]
   if any(sign(v)<=0 for v in vals):continue
   tags=[]
   for j,v in enumerate(vals):
    k=next((k for k in range(j) if sign(vals[k]-v)==0),None)
    tags.append(tags[k] if k is not None else len(set(tags)))
   if ''.join(map(str,tags))!=item['w']:continue
   out.append({'id':i,'p':put(fac),'interval':list(map(str,interval)),'q':[[str(sp.expand(v).coeff(z,0)),str(sp.expand(v).coeff(z,1))] for v in q],'word':item['w']})
Path('q6-physical-lines.json').write_text(json.dumps(out,separators=(',',':')))
print(len(out),collections.Counter(len(v['p'])-1 for v in out),len(set(v['id'] for v in out)),flush=True)
