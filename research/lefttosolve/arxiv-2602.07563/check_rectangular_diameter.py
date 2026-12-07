"""Rigorous scalar tail bounds in the two intermediate rectangular regimes.

All constants and Taylor interval endpoints are rational. Activity and
angular holomorphy are established in the companion proof, not tested here.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

@lru_cache(None)
def expbounds(x):
    n=45
    p=sum(x**j/factorial(j) for j in range(n+1))
    err=abs(x)**(n+1)/factorial(n+1)/(1-abs(x)/(n+2))
    return (p-err,p+err)

def plus(x,y):
    return x[0]+y[0],x[1]+y[1]

def times(x,c):
    a,b=c*x[0],c*x[1]
    return min(a,b),max(a,b)

def j(p,T):
    return (T,T) if p==0 else times(plus(expbounds(p*T),(-1,-1)),1/p)

def upper(p,T):
    # integral of exp(p s)+int_0^s exp(p x)dx
    if p==0: return (T+T*T/2,)*2
    return plus(j(p,T),times(plus(j(p,T),(-T,-T)),1/p))

def lower(p,T,r):
    if r==0: return j(p,T)
    return plus(j(p,T),times(plus(j(p,T),times(j(r-1,T),-1)),r/(p+1-r)))

def phi(p,T):
    return plus(expbounds(p*T),j(p,T))

def main():
    for A,H,r in [(F(5),F(8,5),F(0)),(F(39,10),F(9,5),F(39,100))]:
        # Monotonicity in p permits lower and upper bin endpoints.
        for n in range(100):
            lo,hi=F(n,200),F(n+1,200)
            assert upper(hi,A)[1] < F(99,100)*expbounds(A-H)[0]*lower(lo,H,r)[0]
            assert phi(hi,A)[1] < F(85,100)*upper(lo,A)[0]
        a=F(1,10)
        assert a*phi(F(1,2),a)[1] < F(1,2)*expbounds(-H)[0]*lower(0,H,r)[0]
        assert F(1,2)/(1-expbounds(-A/2)[1]) < F(3,5)
        print("A",A,"H",H,"lower reward",r,"100 parameter bins verified")
    A=F(399,100)
    assert (A+A*A/2)*expbounds(-A)[1] < expbounds(-1)[0]*(1-expbounds(-1)[1])
    print("low-p cutoff A=3.99 upper tail strictly below reference mass")
if __name__=="__main__":
    main()
