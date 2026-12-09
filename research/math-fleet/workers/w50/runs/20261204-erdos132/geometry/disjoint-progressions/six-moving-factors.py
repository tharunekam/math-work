import json,collections
from pathlib import Path
import sympy as sp
s=sp.Symbol('s')
charts=[(s,8*s-12),(s,8*s),(sp.Integer(2),s),(sp.Integer(3),s),(s,4*s),(s,4*s+12),(s,sp.Integer(4)),(s,sp.Integer(16))]
raw=json.loads(Path('q6moving.json').read_text());out=[]
for i,allpolys in enumerate(raw):
 Z,R=charts[i];polys=set()
 for row in allpolys:
  p=sp.Poly.from_list(list(reversed(list(map(int,row)))),s,domain=sp.ZZ)
  for f,_ in p.factor_list()[1]:polys.add(tuple(map(int,reversed(f.all_coeffs()))))
 con=[]
 for poly in sorted(polys):
  p=sp.Poly.from_list(list(reversed(poly)),s,domain=sp.QQ)
  if ((R-Z**2).as_poly(s).rem(p)).is_zero:continue
  coords=[(-2,0),(0,0),(2,0),(-2,1),(0,1),(2,1)]
  def norm(x,y):return sp.Poly(x*x+2*x*y*Z+y*y*R,s,domain=sp.QQ).rem(p)
  L=set(norm(x-v,y-w).as_expr() for j,(x,y) in enumerate(coords) for v,w in coords[:j])
  if len(L)!=6 or 0 in L:continue
  good=False
  W=sp.Poly(R-Z**2,s,domain=sp.QQ).rem(p)
  for (a,b),_ in p.intervals(eps=sp.Rational(1,1000)):
   if a==b:ok=W.eval(a)>0
   else:
    while W.count_roots(a,b):a,b=sp.polys.polytools.refine_root(p,a,b,steps=5)
    ok=W.eval((a+b)/2)>0
   good|=bool(ok)
  if good:con.append(list(poly))
 out.append(con);print(i,len(con),collections.Counter(len(g)-1 for g in con),flush=True)
Path('q6moving-physical.json').write_text(json.dumps(out,separators=(',',':')))
