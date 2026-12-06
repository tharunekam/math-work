from sympy import symbols, cancel,factor,Poly,gcd,degree
t=symbols('t')
a=(t*t+2*t-1)/(1+t*t)
c=(-t*t+2*t+1)/(1+t*t)
u=cancel(a*c);v=cancel((c*c-a*a)/2)
N=t**4-6*t*t+1;D=(1+t*t)**2
L=cancel(4*(4*u*u-1)/u);A=cancel((4*u*u+1)**2/u**2);B=cancel(L*L*v*v)
marks=[a,-a,1,-1,c,-c,1/(4*u)]
S=(N*D)**2
Z=[]
for z in marks:
 X=cancel(L*(z-u));v=cancel(S*(A+X+B/X));Z.append(v)
from math import gcd as int_gcd,isqrt
from itertools import combinations
from sympy import factor_list, prod, resultant
F=[]
for z in Z:
    constant, factors = factor_list(z)
    root = isqrt(int(constant))*prod(f**(k//2) for f,k in factors)
    assert cancel(root*root-z)==0
    F.append(Poly(root,t,domain='ZZ'))
assert all(g.degree()==8 for g in F)
def local_bound(g,h,l):
    for exponent in range(1,10):
        modulus=l**exponent
        gs=[int(x)%modulus for x in g.all_coeffs()]
        hs=[int(x)%modulus for x in h.all_coeffs()]
        def ev(c,v):
            y=0
            for a in c:
                y=(y*v+a)%modulus
            return y
        if not any(ev(gs,k)==ev(hs,k)==0 for k in range(modulus)) and not any(ev(gs[::-1],k)==ev(hs[::-1],k)==0 for k in range(0,modulus,l)):
            return exponent-1
    raise ArithmeticError('unresolved local bound')
from math import gcd as igcd
N=t**4-6*t**2+1
D=(1+t*t)**2
C=(4*N*N+D*D)**2
S=16*N*(4*N*N-D*D)*t*(1-t*t)
branches=[Poly(C-2*S,t,domain='ZZ'),Poly(C+2*S,t,domain='ZZ')]
for u in F[:2]:
    assert sum(abs(k) for k in u.all_coeffs()) == 336
    for E in branches:
        value=abs(int(resultant(u**2,E)))
        assert value==2**296*5**4
        assert local_bound(u**2,E,2)==8
        assert local_bound(u**2,E,5)==2
assert 128*7**8 > 336**2*6400
def homog(g,m,n):
    return sum(int(k)*m**(g.degree()-j)*n**j for j,k in enumerate(g.all_coeffs()))
pairs=choices=0
for n in range(2,7):
    for m in range(1,n):
        if igcd(m,n)>1:continue
        pairs+=1
        p,q=sorted(homog(g,m,n) for g in branches)
        assert p>0 and q>p
        for u in F[:2]:
            z=homog(u,m,n)**2
            for k in range(2,(z-1)//q+1):
                choices+=1
                assert k*(z-p)%(z-k*p) or k*(z-q)%(z-k*q)
assert (pairs,choices)==(11,14)
print('All four resultant and local bounds verified. 11 parameter pairs, 14 possible first factors, zero integral ratio pairs.')
