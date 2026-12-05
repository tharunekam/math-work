"""Verify the function-field group law and coefficient positivity certificates."""
from pathlib import Path
from sympy import QQ, field, symbols, Poly, Rational, cancel, factor, sympify
import json
base=Path(__file__).resolve().parent
expected=(base/'fifth-generic.txt').read_text().strip()
K,s,w=field('s,w',QQ)
v=(s-1)*w;b=s*s*(s+1)*w-2*s-1;c=1+v*b
a2=b+c+b*c;a1=1+b+c;a3=b*c
def add(p,q):
    x,y=p;z,t=q
    k=(3*a3*x*x+2*a2*x+a1)/(2*y) if p==q else (t-y)/(z-x)
    X=(k*k-a2)/a3-x-z
    return X,k*(x-X)-y
R=(s*s*v-2*s+1,s*(s-1)*(s*s*w-2)*(s*s*w-1)*((s*s-1)*w-2))
for x,y in [R]:
    assert y*y==(1+x)*(1+b*x)*(1+c*x)
P=add((K.zero,K.one),add(R,R))
H=add(P,(-1/c,K.zero))[0]
assert H==K.from_expr(sympify(expected))
S,W,U,V=symbols('s w U V')
H=sympify(expected,locals={'s':S,'w':W})
L=S*(S-2)*(S*S*(S+1)*W-2*S-1)*W+S-1
A=cancel((S**2*((S-1)*W-1)-(S-2)**2*H)*L**2)
def cert(name,s0,w0,k):
    ans=[]
    for p in [A,L**2-k*A]:
        z=Poly(p.subs({S:s0,W:w0}),U,V)
        assert all(q>0 for q in z.coeffs()) and z.TC()>0
        ans.append({'monomials':len(z.terms()),'minimum_coefficient':str(min(z.coeffs())),'constant':str(z.TC())})
    return [name,ans]
print(json.dumps(dict(certificates=[cert('integer >=3',3+U,1+V,1),cert('integer <=-2',-2-U,-1-V,1),cert('rational >=3',3+U,1+V,2*W),cert('rational <=-5/2',-Rational(5,2)-U,-1-V,-2*W)],verified_group_identity=True),indent=2))
