"""Exact algebra and real-sector witnesses for the full-index prime families."""
from math import gcd
import sympy as sp
from joint_height import maps,prime_set,padic
from low_index_seeds import rows,height

x,y=sp.symbols('x y')
A=x**3-3*x*y*y+y**3
B=-3*x*y*(x-y)
C=x*x-x*y+y*y
f=sp.expand(A-B)
assert sp.expand(A**2+A*B+B**2-C**3)==0
assert sp.Poly(f.subs(y,1),x).is_irreducible
assert sp.discriminant(f.subs(y,1),x)==729

for k in (-4,9,-3):
    r,s=maps(k,1)
    assert r[1]==s[1]
    assert prime_set(r)|prime_set(s)=={3}
    assert padic(r,s,3)==padic(s,r,3)==0
    print("signed multiplier",k,"shared-denominator degree",len(r[0])-1,"identical cancellations for all primitive inputs",flush=True)
for k,n,m,x0,y0 in [(-8,1,2,50,-11),(9,1,-3,33,-4)]:
    assert gcd(x0,y0)==1
    a,b=(int(z.subs({x:x0,y:y0})) for z in (A,B))
    seed=rows(a,b,k,n,m)
    assert seed is not None and seed[2][0]<seed[0][1]
    if k==9:assert seed[1][0]<seed[0][1]
    print("sector",k,"direction",(x0,y0),"A,B,F",a,b,a-b,
          "axis approximations",[float(seed[0][1])]+[float(s) for s,u in seed[1:]],flush=True)
    # A simple unimodular matrix with the prescribed row sums.
    for h in range(-max(abs(x0),abs(y0)),max(abs(x0),abs(y0))+1):
        if (h*y0-1)%x0==0:
            j=(h*y0-1)//x0
            break
    M=sp.Matrix([[h,x0-h],[j,y0-j]])
    assert M.det()==1 and M*sp.Matrix([1,1])==sp.Matrix([x0,y0])
    t1,t2=sp.symbols('t1 t2')
    X,Y=sp.Matrix([-1,0])+9*M*sp.Matrix([t1,t2])
    F=sp.Poly(f.subs({x:X,y:Y}),t1,t2)
    assert F.eval({t1:0,t2:0})==-1
    assert all(c%9==0 for t,c in F.terms() if t!=(0,0))
    print("unimodular row matrix",M.tolist(),"constant polynomial value −1, all outputs −1 mod9")
