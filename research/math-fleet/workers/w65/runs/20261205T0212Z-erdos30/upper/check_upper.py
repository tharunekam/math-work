"""Independent exact checks of the affine and two-point-noise relaxations."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
import json


def parameters(k, noisy):
    a = isqrt(k*k//24) if noisy else 0
    if noisy and 24*a*a < k*k:
        a += 1
    count, weight, best, hstar = 0, 0, Fraction(0), 0
    for h in range(1, k):
        count += k - h
        weight += h*(k - h)
        candidate = Fraction(count*(count+1)+4*a*count, 2*weight)
        if candidate > best:
            best, hstar = candidate, h
    return a, -(-best.numerator // best.denominator), hstar


def twolag_margin(k):
    a, step, h = parameters(k, True)
    r = 2*k-3
    scatter = Fraction((k-1)*(k-2)*step*step + (2*r*r-10)*a*a, r)
    margin = scatter - Fraction(r*(r*r-1), 12)
    return dict(K=k, noise=a, step=step, maximizing_lag=h,
                two_lag_margin=str(margin),
                normalized_deficit=round(float(-margin)/k**2.5, 7))


def check(k):
    a, step, _ = parameters(k, True)
    n = (k-1)*step+2*a
    masks = [(d, S) for d in range(1,k) for r in range(1,k-d+1)
             for S in combinations(range(k-d),r)]
    all_variance = [0]*len(masks)
    for signs in product((-1,1),repeat=k):
        marks = [step*i+a*(1+s) for i,s in enumerate(signs)]
        differences = sorted(y-x for x,y in combinations(marks,2))
        for vector in [differences, [n+1-x for x in reversed(differences)]]:
            tot = 0
            for rank, x in enumerate(vector,1):
                tot += x
                assert 2*tot >= rank*(rank+1)
        for j,(d,S) in enumerate(masks):
            values = [marks[i+d]-marks[i] for i in S]
            r = len(S)
            all_variance[j] += r*sum(x*x for x in values)-sum(values)**2
    for (d,S),tot in zip(masks,all_variance):
        r=len(S)
        assert 12*tot >= (2**k)*r*r*(r*r-1)
    return (len(masks), 2**k)


if __name__=="__main__":
    first = next(k for k in range(4,401) if Fraction(twolag_margin(k)["two_lag_margin"])<0)
    print(json.dumps(dict(small_cases={k:check(k) for k in range(3,10)},
                          first_two_lag_failure=first,
                          samples=[twolag_margin(k) for k in [first,128,512,2048,8192,32768,131072]]),indent=2))
