"""Independent exact expansions and margins, without a prime search."""
import sympy as sp
from fractions import Fraction as F

p,q,r,k=sp.symbols('p q r k')
N=k+1
A=N*(q-1)
B=k*q
F_p=1+p+p**2+p**3+p**4
R=1+r+r*r
ell=(q-N)*p-A
d=A*(p-1)-ell*r
J=B*R*p-A*r*r*(p-1)
g=B*F_p*R-A*p**4*r*r
C=8*q**4+4*q**2+3
H=sum(q**(2*j) for j in range(5))
Cplus=q**4+q**3+q**2+q+1
Cminus=q**4-q**3+q**2-q+1
checks=[
    J-(r+1)*d+ell,
    J*p**4-B*R-g*(p-1),
    d*p**4*r**2-B*(p**5+r**3-1)-g*(p-1)*(r-1),
    64*H-C**2-40*q*q-55,
    (q+1)*Cplus*Cminus-sum(q**j for j in range(10)),
]
assert all(sp.expand(x)==0 for x in checks)
assert 2**5*3**4 < 6**5
assert 2**5*3**14 < 54**5
assert 64**5*4**5 == 1024**4
assert 3*(40*13**4+55*13**2)<16*(8*13**4+4*13**2+3)
assert 40- F(64,13) > 30
print('Five exact identities and the indicated strict rational margins passed.')
