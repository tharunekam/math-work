"""Reconstruct the rational chart, squarefree support and quintic scalar classes."""
from pathlib import Path
from functools import reduce
import itertools,json
import sympy as s
base=Path(__file__).resolve().parent
source=base.parent/'elliptic-search'
p=43;u,v,r=s.symbols('u v r');slope=7+1/u
A=(-7*v-3)/4; B=(v*v-3*v-12)/4
q=s.cancel((r*r+A*r+B).subs(r,-1+slope*(v-1))/(v-1))
vv=s.factor(-q.subs(v,0)/s.diff(q,v));rr=s.cancel(-1+slope*(vv-1))
c=s.factor(1+vv*(vv+5)/12)
D=s.expand(u*u*(slope*slope-s.Rational(7,4)*slope+s.Rational(1,4)))
Nv=s.cancel(D*vv);Nc=s.cancel(D*D*c)
assert s.factor((r*r+A*r+B).subs({v:vv,r:rr},simultaneous=True))==0
lines=(source/'full-conic-input-43.txt').read_text().splitlines()
def ints(expr):
    a=s.Poly(expr,u).all_coeffs()
    return [int(v.p)*pow(int(v.q),-1,p)%p for v in reversed(a)]
def entry(line): return list(map(int,line.split()))[1:]
assert list(map(ints,[D,Nv,Nc]))==list(map(entry,lines[1:4]))
seen=[]; classes=[]
for tag,site,indices in [('I',1,(0,1)),('O',0,(0,2)),('Z',-5,(0,2)),('P',4,(1,2)),('Q',3,(1,2))]:
    poly=s.Poly(Nv-site*D,u)
    assert poly.degree()==2 and s.gcd(poly,s.Poly(D,u)).degree()==0
    for f,e in poly.factor_list()[1]:
        assert e==1;f=f.monic()
        seen.append(f);classes.append(indices)
assert len(seen)==8==len(set(seen))
lst=list(map(entry,lines[5:13]));mapping=[lst.index(ints(a.as_expr())) for a in seen]
assert sorted(mapping)==list(range(8))
masks=set()
for chosen in itertools.product([0,1],repeat=8):
    m=[0,0,0]; deg=[0,0,0]
    for j,q in enumerate(chosen):
        if q:
            for l in classes[j]:m[l]|=1<<mapping[j];deg[l]+=seen[j].degree()
    if all(d%2==0 for d in deg):masks.add(tuple(m))
inputs=[tuple(map(int,line.split())) for line in lines[14:]]
assert len(masks)==len(inputs)==64 and masks==set(inputs)
x=(vv*vv+vv-11)*(vv**3+2*vv*vv-18*vv-27)/108
polys=[s.cancel(D**d*y) for d,y in [(5,1+x),(6,1+vv*x),(7,1+c*x)]]
m=[]; constants=[]
for i,F in enumerate(polys):
    poly=s.Poly(F,u);factors=poly.factor_list()[1]
    assert s.gcd(poly,s.Poly(D,u)).degree()==0
    odd=[a.monic() for a,e in factors if e%2];assert all(a in seen for a in odd)
    m.append(sum(1<<mapping[seen.index(a)] for a in odd))
    constants.append(poly.LC())
row=inputs.index(tuple(m));assert row==11
def squareclass(v):
    a,b=[int(w) for w in s.Rational(v).as_numer_denom()];ord=0
    while a%p==0:a//=p;ord+=1
    while b%p==0:b//=p;ord-=1
    assert ord%2==0
    return 1 if pow(a*pow(b,-1,p)%p,21,p)==1 else 2
pair=[squareclass(c/constants[0]) for c in constants[1:]]
assert pair==[2,2]
out=dict(D=str(D),Nv=str(Nv),Nc=str(Nc),rational_factors=len(seen),masks_checked=len(masks),quintic_label=row,quintic_masks=m,leading_constants=list(map(str,constants)),quintic_scalar_classes=pair)
(base/'input-replay.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
