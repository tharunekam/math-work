"""Exhaust the depressed cubic image formula over small prime fields."""
from collections import Counter
from fractions import Fraction
from random import Random

def prime(n):
    return n>1 and all(n%k for k in range(2,int(n**.5)+1))

def legendre(x,p):
    z=pow(x%p,(p-1)//2,p)
    return -1 if z==p-1 else z

if __name__=='__main__':
    cases=0; rng=Random(41)
    for p in filter(prime,range(5,258)):
        for u in range(p):
            vals=Counter((x**3+u*x)%p for x in range(p))
            if u:
                assert 3*len(vals)==2*p+legendre(-3,p)
                assert sum(v==2 for v in vals.values())==sum((3*x*x+u)%p==0 for x in range(p))
            elif p%3==1:assert len(vals)==(p+2)//3
            else:assert len(vals)==p
            cases+=1
    for _ in range(1000):
        xs=sorted(rng.sample(range(-100,101),rng.randrange(12,40)))
        a=rng.choice((-9,-5,1,2,12));b,c,d=(rng.randrange(-10**8,10**8) for j in range(3))
        ys=[a*x**3+b*x*x+c*x+d for x in xs];R=max(ys)-min(ys);h=(len(xs)-1)//3
        assert 3*abs(a)*h**3<=2*R and abs(a)*len(xs)**3<=43*R
    print(cases,'prime field image and fiber formulas, 1000 integral interpolation tests passed')
