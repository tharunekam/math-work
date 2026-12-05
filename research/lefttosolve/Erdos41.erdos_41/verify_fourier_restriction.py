"""Exact group-ring checks for the finite B3 Fourier restriction and sharpness."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement,product
import json


def moment_row(p):
    return [t+(3*p)*(t*t%p)+(3*p)**2*(t**3%p) for t in range(p)]


def test(p):
    a=moment_row(p)
    unordered=list(combinations_with_replacement(a,3))
    assert len({sum(t) for t in unordered})==len(unordered)
    k=257
    modulus=1300*k*p**3
    assert max(a)<13*p**3
    assert Fraction(k*max(a),modulus)<Fraction(1,100)
    assert 1-Fraction(8,100)**2/2>Fraction(99,100)
    weights=[1+((17*i+3)%11)-5 for i in range(p)]
    mass2=sum(w*w for w in weights)
    results=[]
    length=max(a)+1
    for m in [7,137,3*length+1]:
        triple=defaultdict(int)
        for i,j,l in product(range(p),repeat=3):
            triple[(a[i]+a[j]+a[l])%m]+=weights[i]*weights[j]*weights[l]
        l2=sum(c*c for c in triple.values())
        lifts=(3*length-2+m-1)//m
        bound=6*lifts*mass2**3
        assert l2<=bound
        results.append(dict(modulus=m,convolution_sq=l2,bound=bound))
    return dict(prime=p,points=p,max_value=max(a),unordered_triples=len(unordered),
                arbitrary_frequency_count=k,sharpness_modulus=modulus,weight_norm_squared=mass2,
                exact_weighted_tests=results)


if __name__=="__main__":
    print(json.dumps([test(p) for p in [5,7,11,17,31]],indent=2))
