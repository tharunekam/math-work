"""Exact finite-field and small-prime controls for the fixed-difference theorem."""
from math import isqrt
import json


def image(p, coeff):
    return {(x**3*coeff[0]+coeff[1]*x)%p for x in range(p)}


def audit(bound=251):
    rec=dict(bound=bound,primes=0,differenceRows=0,targetAndDifference=0,
             pureRows=0,attainsMinimum=0,dyadicControls=0,triadicControls=0)
    for p in range(5,bound+1):
        if any(p%q==0 for q in range(2,isqrt(p)+1)): continue
        full=(1<<p)-1
        cubic=image(p,(1,-1))
        smooth={(z**3-z)%p for z in range(p) if (3*z*z-1)%p}
        assert smooth==cubic and len(cubic)==(2*p+(1 if p%3==1 else -1))//3
        bits=sum(1<<x for x in smooth)
        for r in range(p):
            b=(6*r*r-2)%p
            g=image(p,(2,b))
            total=0
            for v in g:
                total|=((bits<<v)|(bits>>(p-v)))&full
            assert total==full
            if b:
                assert len(g)==len(cubic)
            else:
                rec['pureRows']+=1
                rec['attainsMinimum']+=len(g)+len(cubic)==p+1
            rec['differenceRows']+=1
            rec['targetAndDifference']+=p
        rec['primes']+=1

    def f(z): return z**3-z
    def pyr(a): return a*(a+1)*(2*a+1)//6
    table={f(z)%1024:z for z in range(1,1024,4)}
    for n in range(128):
        for r in range(128):
            j=(1+r)%2
            z=table[(24*n-2*j**3-(6*r*r-2)*j)%1024]
            a,b,c=(j+r-1)//2,(j-r-1)//2,(z-1)//2
            assert a-b==r and (2*a+1,2*b+1,2*c+1)==(j+r,j-r,z)
            assert 24*(pyr(a)+pyr(b)+pyr(c)-n)==f(z)+2*j**3+(6*r*r-2)*j-24*n
            rec['dyadicControls']+=1
    for n in range(27):
        for r in range(27):
            assert any((f(z)-24*n)%27==0 for z in range(27))
            rec['triadicControls']+=1
    return rec


if __name__=='__main__': print(json.dumps(audit(),indent=2))
