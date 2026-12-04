"""Prime-twist sectors, explicit exact indices and opposite-curve saturation."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd
import sympy as sy
from sympy import primerange,isprime
from index_sixteen_verify import H,axis,rows,jmul
from index_four_verify import plus

def grid(a,b,k,n,m):
    v=F(a,b)
    pts={1:(F(1),v)}
    for j in range(2,abs(k)+1):
        i=j//2
        pts[j]=plus(pts[i],pts[j-i],lambda z:z)
    for j in list(pts):
        lo,hi=pts[j];pts[-j]=(-hi,-lo)
    L=pts[k][0]
    g=[tuple(q/L for q in pts[j]) for j in (k,n,m)]
    r=g[0][1]
    assert r>1 and all(u>s>1 for s,u in g[1:]) and len({t for row in g for t in row})==6
    assert all(u**3-s**3==r**3-1 for s,u in g)
    return g

def generator(a,b,bound,cert):
    d=a**3-b**3
    w=F(a**3+b**3,d)
    assert F(7,6)**(3*(bound+1)**2)>46*H(w)**3
    assert list(primerange(2,bound+1))==list(cert)
    for ell,p in cert.items():
        assert isprime(p) and p%3==2 and (p+1)%ell==0 and d%p
        g=(12*d*pow(a-b,-1,p)%p,36*d*(a+b)*pow(a-b,-1,p)%p,1)
        assert jmul((p+1)//ell,g,p)[2]!=0 and jmul(p+1,g,p)[2]==0

def sectors():
    x,y=sy.symbols('x y')
    A=x**3-3*x*y*y+y**3;B=-3*x*y*(x-y);C=x*x-x*y+y*y
    f=sy.expand(A-B)
    assert sy.expand(A*A+A*B+B*B-C**3)==0
    pol=sy.Poly(f.subs(y,1),x)
    assert pol.is_irreducible and pol.discriminant()==729
    for x0,y0,k,n,m in ((50,-11,-8,1,2),(33,-4,9,1,-3)):
        a,b=[int(j.subs({x:x0,y:y0})) for j in (A,B)]
        c=x0*x0-x0*y0+y0*y0
        assert a>b>0 and (F(a,c)**3-F(b,c)**3)==a-b
        g=grid(a,b,k,n,m)
        s1,s2=g[1][0],g[2][0];r=g[0][1]
        assert s2<r and (k<0 or s1<r)
        h=pow(y0,-1,x0);j=(h*y0-1)//x0
        mat=sy.Matrix([[h,x0-h],[j,y0-j]])
        assert mat.det()==1 and list(mat*sy.Matrix([1,1]))==[x0,y0]
        X,Y=sy.Matrix([-1,0])+9*mat*sy.Matrix([x,y])
        hpol=sy.Poly(f.subs({x:X,y:Y},simultaneous=True),x,y)
        assert hpol.coeff_monomial(1)==-1 and all(int(c)%9==0 for t,c in hpol.terms() if t!=(0,0))
        print("open real sector",k,"A,B,F",a,b,a-b,"unimodular transform",list(mat),"verified")

def finite_examples():
    cases=[(23,22,-8,1,2,8,{2:5,3:11,5:29,7:41},[(786,785,0,9,776,1596,507),(796,798,-56,-47,740,1605,515)]),
           (7,3,9,1,-3,6,{2:5,3:11,5:29},[(683,687,F(-9,2),F(9,2),F(1357,2),1383,443),(683,687,-4,5,678,1383,443)])]
    for a,b,k,n,m,cap,cert,exp in cases:
        generator(a,b,cap,cert)
        g=grid(a,b,k,n,m);r=g[0][1]
        assert all(H(s)<H(r) for s,u in g[1:])
        print("seed",k,"strict axis height bits",[H(r).bit_length()]+[H(s).bit_length() for s,u in g[1:]],"generator index cap",cap,"certificates",cert)
        for i in (1,2):
            D,P,Q,l=axis(g,i,exp[i-1])
            rows(i,D,P,Q,l,f'saturation_seed{abs(k)}_axis{i}.tsv')

if __name__=='__main__':
    sectors();finite_examples()
