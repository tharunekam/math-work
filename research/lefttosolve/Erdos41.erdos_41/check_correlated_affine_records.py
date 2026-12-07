"""Integer checks for affine rounding of correlated records and the parity example."""
from collections import Counter
from itertools import combinations_with_replacement, product
import json


def cyclic_runs(selected, q):
    if len(selected) == q:
        return 1
    return sum((a-1) % q not in selected for a in selected)


def coarse_check():
    tests = 0
    signed = ((1,), (1,-1), (1,1,-1), (1,1,1))
    sites = (0,1,4,13,40)
    for p,den,c in [(14,4,1),(18,5,4),(23,7,6)]:
        b = [(p*x+c)//den for x in sites]
        for signs in signed:
            # Take a correlated selection with distinct initial integer labels.
            labels = {}
            for tup in product(range(len(sites)), repeat=len(signs)):
                if sum((j+1)*i for j,i in enumerate(tup)) % 3 == 1:
                    continue
                s = sum(sign*sites[i] for sign,i in zip(signs,tup))
                labels.setdefault(s, sum(sign*b[i] for sign,i in zip(signs,tup)))
            ideal = [(p*s+c)//den for s in labels]
            values = list(labels.values())
            k = len(signs)
            assert all(abs(u-v) <= k for u,v in zip(ideal,values))
            m = len(ideal)
            for q in range(2,10):
                ca = Counter(u % q for u in ideal)
                cb = Counter(u % q for u in values)
                # total variation of the ideal law, in units 1/(m*q).
                tv = sum(max(0,q*ca[r]-m) for r in range(q))
                for mask in range(1 << q):
                    selected = {r for r in range(q) if mask & (1 << r)}
                    bu = abs(q*sum(cb[r] for r in selected)-len(selected)*m)
                    assert bu <= tv+2*k*cyclic_runs(selected,q)*m
                    tests += 1
    return tests


def matching_check():
    digits = 0
    sites = []
    lens = []
    for j in range(1,9):
        private = [16**(digits+i) for i in range(j)]
        center = 16**(digits+j)
        digits += j+1
        pairs = [(y,center-3*y) for y in private]
        assert len({x+y for x,y in pairs}) == j
        assert all(3*x+y == center and x != y for x,y in pairs)
        for x,y in pairs:
            # The Fourier terms that project onto frequency (center,4)
            # satisfy h+k=4 and h*x+k*y=center; the solution is (3,1).
            assert center-4*x == y-x != 0
        sites.extend(x for pair in pairs for x in pair)
        lens.append(j)
    sums = [sum(t) for t in combinations_with_replacement(sites,3)]
    assert len(sites) == len(set(sites)) and len(sums) == len(set(sums))
    return dict(matchingSizes=lens,sites=len(sites),distinctTripleSums=len(sums))


if __name__ == '__main__':
    print(json.dumps(dict(coarseSetChecks=coarse_check(),parityMatching=matching_check()),indent=2))
