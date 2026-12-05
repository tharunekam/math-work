"""Verified primitive quartic Thue prerequisites for the unresolved unbounded third."""
from math import gcd,prod
from functools import reduce
import json
from sympy import Poly,Symbol,resultant
from third import corpus
from origins import factor


def run():
    t=Symbol('t');out={}
    for ratio in corpus():
        B,C=ratio.as_integer_ratio();D=C-B
        J=Poly(-3*t**4+4*(B+C)*t**3-6*B*C*t**2+B**2*C**2,t)
        H=Poly(4*(t-B)*(t-C)*(t**2-B*C),t)
        res=abs(int(resultant(J,H)))
        assert res==2**12*B**5*C**5*D**6 and J.is_irreducible
        cont=int(J.content())
        fs={2:12}
        for v,e in ((B,5),(C,5),(D,6)):
            for p,k in factor(v).items():fs[p]=fs.get(p,0)+e*k
        assert prod(p**e for p,e in fs.items())==res
        # |J(m,n)| divides the resultant; primitive binary cubic or quartic has nonzero RHS.
        out[str(ratio)]=dict(J=list(map(int,J.all_coeffs())),positive_resultant=res,
                             resultant_factorization=fs,naive_positive_divisors=prod(e+1 for e in fs.values()),
                             polynomial_content=cont)
    return out
if __name__=='__main__':print(json.dumps(run(),indent=2))
