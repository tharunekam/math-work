from pathlib import Path
from runpy import run_path
from fractions import Fraction
from sympy import Matrix,cancel
from itertools import product
local_dir=Path(__file__).resolve().parent
prior=run_path(str(local_dir/'verify-regular-sections.py'))
for name in ('P','t','E','F','G','Pd','Td','bad','base','poly','evaluate','add_numbers','integral','forms'):
    globals()[name]=prior[name]
from itertools import product
from sympy import Rational
def mat_at(t0,A,B,C,D):
    if C==0:scale=1
    else:scale=(A*A+C*C)**8
    z0=Rational(A*t0+B,C*t0+D)
    multiplier=Rational((C*t0+D)**16,scale)
    m2=(multiplier**Rational(3,2))
    assert m2.is_Rational
    curve0=[Fraction(poly(r).eval(t0)) for r in (E,F)]
    curves=[Fraction(poly(r).eval(z0)*multiplier) for r in (E,F)]
    assert sorted(curve0)==sorted(curves)
    e0,f0=curve0
    pts=[evaluate(P[k],t0) for k in base]
    options={}
    for v,ti in integral:
        R=None
        for u,q in zip(v,pts):
            if u:R=add_numbers(R,(q[0],u*q[1]),e0,f0)
        options[R]=list(v);options[(R[0],-R[1])]=[-x for x in v]
    images=[]
    for k in base:
        x,y=evaluate(P[k],z0)
        word=options[x*Fraction(multiplier),y*Fraction(m2)]
        chosen=next(z for z,(v,_) in zip(forms,integral) if v==word or v==[-a for a in word])
        changed=cancel((C*t+D)**16*P[k][0].subs(t,(A*t+B)/(C*t+D))/scale)
        assert poly(changed)==chosen
        images.append(word)
    return images
transforms=[(1,0,0,1),(0,1,1,0),(1,-1,1,1),(-1,1,1,1)]
actions=[mat_at(2,*M) for M in transforms]
assert actions==[mat_at(3,*M) for M in transforms]
print('actionmatrices',actions,flush=True)
from fractions import Fraction as Fr
ls=[[Fr(-1),-Fr(9,2),-Fr(73,3)],[Fr(1),-Fr(9,2),Fr(73,3)],[-Fr(222,125),Fr(9),-Fr(553346,15625)]]
def order(v,j):
    W=v[0]+v[2]+v[4]
    if v[1]!=2*W or v[3]!=W or j!=W%2:return 0
    for k in range(3):
        if v[0]*ls[0][k]+v[4]*ls[1][k]+W*ls[2][k]:return k+1
    raise AssertionError('torsion')
byS={}
cert=[]
for v in product(range(-2,3),repeat=5):
    if next((c for c in v if c),0)<=0:continue
    norm=int((Matrix([v])*G*Matrix(v))[0])
    if norm>160:continue
    for j,mask in enumerate(Td):
        for u,b in zip(v,Pd):
            if u%2:mask^=b
        h=norm//4+sum(r[3] for i,r in enumerate(bad) if mask>>i&1)//2
        assert norm%4==0 and 16<=h
        # The two torsion labels that can meet O are infinity and the root 0.
        # All these substitutions preserve those labels and may permute E,F.
        orders=tuple(order([sum(v[i]*M[i][k] for i in range(5)) for k in range(5)],j) for M in actions)
        if h==16+2*sum(orders):
            poles=tuple(i for i,o in enumerate(orders) if o)
            byS[poles]=byS.get(poles,0)+1
            cert.append([v,j,h,orders])
print('S integral',len(cert),byS,flush=True)
import json
assert byS=={():11,(0,):2,(1,):2,(2,):2,(3,):2} and all(j==0 for v,j,h,o in cert)
print('Nineteen nontorsion S-integral abscissas', flush=True)
