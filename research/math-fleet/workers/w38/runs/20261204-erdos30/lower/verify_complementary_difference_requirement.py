"""Exact small-period check of the necessary short-difference multiplicity."""
import itertools
import json
from collections import Counter


def verify():
    sets = ordinary = cases = 0
    for M in range(3, 13):
        for b in range(1, M+1):
            for subset in itertools.combinations(range(1, M), b-1):
                S = (0,) + subset
                D = Counter(y-x for x, y in itertools.combinations(S, 2))
                sidon = all(count == 1 for count in D.values())
                m = Counter((y-x) % M for x in S for y in S)
                sets += 1
                ordinary += sidon
                W = [[sum((x-t) % M < a for x in S) for t in range(M)]
                     for a in range(M+1)]
                for a in range(1, M//2+1):
                    lags = [h for h in range(1, M) if min(h, M-h) < a]
                    excess = sum(max(m[h]-1, 0) for h in lags)
                    if sidon:
                        assert excess == 2*sum(h in D and M-h in D for h in range(1,a))
                    centered = sum((M*w-b*a)**2 for w in W[a])
                    baseline = M*(M*(b-1)*a + a*a*(M-b*b))
                    correction = sum((m[h]-1)*(a-min(h,M-h)) for h in lags)
                    assert centered == baseline + M*M*correction
                    var_upper = baseline + M*M*a*excess
                    for d in range(1, min(M-1,M-a+1)+1):
                        K = a+d-1
                        deficit = max(0, b*a-M*min(W[K]))
                        assert M*d*deficit*deficit <= (M-d)*var_upper
                        cases += 1
    return dict(parents=sets, ordinary_sidon_parents=ordinary, inequalities=cases)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
