"""Integer-only capacity certificate: all independent extra prime cubes at D=6."""
from fractions import Fraction
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def fib(n):
    if n == 0:
        return 0, 1
    a, b = fib(n//2)
    c, d = a*(2*b-a), a*a+b*b
    return (d,c+d) if n%2 else (c,d)


def G(q):
    a,b = fib(3*q)
    return 2*b-a


L=47
budgets=[Fraction(11,20),Fraction(27,100),Fraction(9,50)]
assert sum(budgets)==1
for j,A in enumerate(budgets,1):
    q=L**j; v=q-q//L; a,b=A.numerator,A.denominator
    B=(2*q)**2*(a*v//(4*b))
    assert B>1
    assert pow(B,a)*pow(8,12*b)*pow(v,4*b)>pow(13,12*b)*pow(v+1,4*b)
    print('uniform',j,a,b,v,B)

for ell in (p for p in range(5,L) if prime(p)):
    mass=Fraction(0); hs=[]; stops=[]
    for j in (1,2,3):
        q=ell**j; v=q-q//ell
        g,rem=divmod(G(q),G(q//ell)); assert rem==0
        prod=1; h=0; k=1
        while True:
            p=2*k*q+1; k+=1
            if p%5 not in (1,4) or (j<=2 and not prime(p)):
                continue
            prod*=p
            if prod>g:
                break
            h+=1
        hs.append(h); stops.append(p); mass+=Fraction(2*h,v)
    assert mass<(2 if ell in (5,7) else 1)
    print('small',ell,*hs,*stops,str(mass))
print('PASS: all cube groups; at most one hit each at 5 and 7, zero elsewhere')
