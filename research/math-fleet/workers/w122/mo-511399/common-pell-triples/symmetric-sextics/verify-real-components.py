from fractions import Fraction as F
from math import gcd

def check(m,n):
    t = F(m,n)
    radii = sorted([abs((t*t+2*t-1)/(1+t*t)), abs((1+2*t-t*t)/(1+t*t))])
    a,c = radii
    u,v = a*c,(c*c-a*a)/2
    assert 0<a<1<c and v>0 and u*u+v*v==1
    L = 4*(4*u*u-1)/u
    A = (4*u*u+1)**2/(u*u)
    s = abs(L)*v
    p,q = A-2*s,A+2*s
    marks = [a,-a,1,-1,c,-c,1/(4*u)]
    X = [L*(z-u) for z in marks]
    Z = [A+x+s*s/x for x in X]
    assert all((x>0 and z>=q) or (x<0 and 0<=z<=p) for x,z in zip(X,Z))
    assert sum(x>0 for x in X) == (2 if L>0 else 4)
    assert X[-1] == -(4*u*u-1)**2/(u*u)
    assert all(z<=2*q for z in Z[2:])
    assert L<0 or max(Z)<=2*q
    return (a,c,[r/q for r in Z])
count=0
for n in range(2,61):
    for m in range(1,n):
        if gcd(m,n)==1:
            check(m,n)
            count+=1
a,c,z=check(2,5)
assert (a,c)==(F(1,29),F(41,29)) and sum(v>2 for v in z)==2
print(count, z[0], z[1])
