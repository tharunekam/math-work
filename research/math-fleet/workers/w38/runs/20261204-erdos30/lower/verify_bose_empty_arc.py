"""Check the full-cardinality arc for all primitive generators in finite examples."""
from itertools import combinations
from math import gcd
import json
from verify_bose_window_gain import binary_set, prime_set


def certify(b, base):
    m = b*b-1
    lowest = m
    checked = 0
    for u in range(1, m):
        if gcd(u, m) != 1:
            continue
        s = sorted((u*x) % m for x in base)
        gaps = [(s[(i+1) % b]-s[i]) % m for i in range(b)]
        i = max(range(b), key=gaps.__getitem__)
        empty = gaps[i]-1
        assert empty >= 2*b-2
        anchor = s[(i+1) % b]
        lift = sorted(1+(x-anchor) % m for x in s)
        assert lift[-1] <= (b-1)**2
        assert len({y-x for x,y in combinations(lift,2)}) == b*(b-1)//2
        checked += 1
        lowest = min(lowest,empty)
    return {"b":b,"generators":checked,"least_longest_empty_arc":lowest}


if __name__ == "__main__":
    bases = {b:prime_set(b) for b in (3,5,7,11,13,17,19,23,29,31,37,43,61)}
    bases.update({4:binary_set(4,19),8:binary_set(8,67),16:binary_set(16,285)})
    print(json.dumps([certify(b,bases[b]) for b in sorted(bases)],indent=2))
