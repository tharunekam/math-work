"""Independent finite regression for exact modular-grid capacity."""
from itertools import combinations
from math import gcd
import json


def verify(limit=12):
    counts = dict(moduli=0, slope_sets=0, pair_images=0,
                  rectangle_pair_checks=0, optimal_counts=0)
    for q in range(2, limit + 1):
        counts['moduli'] += 1
        full = [(x, y) for x in range(q) for y in range(q)]
        # Pair-image size is computed by literal residue labels, not gcd.
        image = {}
        for s, t in combinations(range(q), 2):
            image[s, t] = len({((y-s*x) % q, (y-t*x) % q) for x, y in full})
            counts['pair_images'] += 1
            assert image[s, t] == q*q//gcd(t-s, q)
        for k in range(1, q+1):
            best = 0
            for slopes in combinations(range(q), k):
                pairs = list(combinations(slopes, 2))
                g = max((gcd(t-s, q) for s, t in pairs), default=1)
                bound = min((image[p] for p in pairs), default=q*q)
                assert bound == q*q//g
                rect = [(x,y) for x in range(q//g) for y in range(q)]
                assert len(rect) == bound
                for s,t in pairs:
                    # Injectivity on actual points, independent of formula.
                    labels = {((y-s*x)%q,(y-t*x)%q) for x,y in rect}
                    assert len(labels) == bound
                    counts['rectangle_pair_checks'] += 1
                # Vertical plus a slope is automatically injective.
                best = max(best,bound)
                counts['slope_sets'] += 1
            gstar = max(d for d in range(1,max(1,k-1)+1) if q%d==0)
            assert best == q*q//gstar
            assert max((gcd(t-s,q) for s,t in combinations(range(k),2)),default=1)==gstar
            counts['optimal_counts'] += 1
    return counts


if __name__ == '__main__':
    print(json.dumps(verify(), sort_keys=True))
