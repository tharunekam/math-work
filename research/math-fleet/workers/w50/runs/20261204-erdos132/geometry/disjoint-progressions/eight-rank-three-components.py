import json
from pathlib import Path
import sympy as sp
a,b=sp.symbols('a b')
out=[]
for i,row in enumerate(json.loads(Path('q8rank3.json').read_text())):
 B=row['b'];piv=[next(i for i,x in enumerate(r) if x) for r in B];free=[i for i in range(5) if i not in piv]
 q=[0]*5;q[free[0]]=a;q[free[1]]=b
 for j,r in zip(piv,B):q[j]=-(r[5]+r[free[0]]*a+r[free[1]]*b)/sp.Integer(r[j])
 t,c,X,Y,H=q;G=H*(t-c*c)-t*X*X-Y*Y+2*c*X*Y
 if sp.expand(G)==0:raise ValueError('unconstrained plane')
 raw=[sp.Integer(1),sp.Integer(4),t,4*t]+[H+s*s+t*v*v-2*s*X+2*v*Y-2*s*v*c for s in [-1,0,1] for v in [-1,0,1]]
 defs=[]
 for f,_ in sp.factor_list(G)[1]:
  gb=sp.groebner([f],a,b,order='lex',domain=sp.QQ);rem=lambda x:gb.reduce(sp.sympify(x))[1]
  vals=set(map(rem,raw))
  if len(vals)!=8 or 0 in vals:continue
  if any(rem(H+2*j*Y+j*j*t-(X+j*c)**2)==0 or rem(t*(H-2*j*X+j*j)-(Y-j*c)**2)==0 for j in [-1,0,1]):continue
  p=sp.Poly(f,a,b,domain=sp.QQ).clear_denoms(convert=True)[1].primitive()[1]
  defs.append([[j,k,int(val)] for (j,k),val in p.terms()])
 if defs:out.append({'id':i,'B':B,'components':defs})
Path('q8rank3components.json').write_text(json.dumps(out,separators=(',',':')))
print(len(out),sum(len(r['components']) for r in out),flush=True)
