"""Cross-check the numerator by interpolation and packed metadata by direct minors."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
from subprocess import run
from sys import argv
from sympy import Matrix, Poly, symbols
from rank5_coefficients import offset

def by_equations(m,n,u):
    z=F(m*n*u,5)
    L={(0,0):F(1)}
    denominator=F(1)
    for i in range(1,6):
        h=n-5+i
        for j in range(i):
            diagonal=(m-j)*h-(i-j)*z
            denominator*=diagonal
            right=h*L[i-1,j]
            if j:
                right+=(m-j)*(h*L[i-1,j-1]+(i-j+1)*z*L[i,j-1])
            L[i,j]=right/diagonal
        L[i,i]=(z*L[i,i-1]+h*L[i-1,i-1])/h
    return L[5,5]*denominator*F(5**10,(m*n)**5)

def interpolation():
    table=offset()
    for a,b in product(range(11),repeat=2):
        v=[sum(c[j]*a**t*b**w for (t,w),c in table.items()) for j in range(11)]
        for u in range(-10,1):
            assert by_equations(5+a,5+b,u)==sum(c*u**j for j,c in enumerate(v))
    return 11**3

def packed_signs(exe):
    x,y=symbols('x y')
    d,s=4,2
    raw=[((-1)**(i+a))*(2+i+3*a-2*b) if (a+b+i)%3 else 0
         for i in range(d+1) for a in range(s+1) for b in range(s+1)]
    T=sum(map(abs,raw))
    w=64*((int(2*factorial(d)*T**d).bit_length()+63)//64)
    payload=' '.join(map(str,[d,s,w]+raw))+'\n'
    result=run([str(exe)],input=payload,text=True,capture_output=True,check=True)
    actual=[list(map(int,ln.split())) for ln in result.stdout.splitlines()]
    it=iter(raw)
    cs=[sum(next(it)*x**a*y**b for a in range(s+1) for b in range(s+1))
        for j in range(d+1)]
    for j in range(d+1):
        if j:
            matrix=Matrix(j,j,lambda row,col:cs[2*col-row+1] if 0<=2*col-row+1<=d else 0)
            r=matrix.det(method='berkowitz')
        else:r=cs[0]
        coeff=Poly(r,x,y).as_dict();p=s*max(j,1)
        all_c=[int(coeff.get((a,b),0)) for a in range(p+1) for b in range(p+1)]
        assert actual[j]==[j,sum(c>0 for c in all_c),all_c.count(0),sum(c<0 for c in all_c),
                           min(all_c),min(all_c[1:]),all_c[0]]
    assert any(row[2] for row in actual) and any(row[3] for row in actual)
    return sum(sum(row[1:4]) for row in actual)

if __name__=='__main__':
    print('exact recurrence grid identities',interpolation(),flush=True)
    print('signed toy determinant digits via direct Berkowitz',packed_signs(Path(argv[1]).resolve()))
