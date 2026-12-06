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
maximum=0
for i,j in combinations(range(7),2):
    r=abs(int(resultant(F[i],F[j])))
    assert r>0
    for l in (2,5,7):
        while r%l==0:r//=l
    assert r==1
    d=prod(l**local_bound(F[i],F[j],l) for l in (2,5,7))
    maximum=max(maximum,d)
    print(i+1,j+1,d)
assert maximum==112 and maximum**2<5**8
