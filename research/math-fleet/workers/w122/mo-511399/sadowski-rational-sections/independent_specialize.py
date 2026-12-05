from math import isqrt,prod
from itertools import combinations
from sympy import symbols,Poly,ZZ,factorint
import json

t=symbols('t')
b=12*t+7
c=12*t*t+19*t+8

def subsets(v):
    return (s for k in range(len(v)+1) for s in combinations(v,k))

def audit(n,delta):
    roots=[-delta*s for s in [b,c,b*c]]
    data=[]
    for e in roots:
        d=Poly(prod(e-r for r in roots if r!=e),t,domain=ZZ)
        scalar,fac=d.factor_list()
        const=list(factorint(abs(int(scalar))))
        F=[f for f,k in fac]
        # All primitive irreducible associates, independent scalar prime factors and both signs.
        bad=[]
        count=0
        for group in subsets(F):
            if not group:continue
            v=prod(int(f.eval(n)) for f in group)
            for p in subsets(const):
                for sign in (1,-1):
                    num=sign*v*prod(p)
                    count+=1
                    if num>=0 and isqrt(num)**2==num:bad.append(num)
        assert not bad
        data.append({'integer_prime_factors':const,'primitive_polynomial_factors':[str(f.as_expr()) for f in F],'signed_nonsquares_checked':count})
    return {'parameter':n,'rows':data}
print(json.dumps([audit(10,1),audit(9,33*t*t+46*t+17)],indent=2))
