"""Check ordinary B3 and the gap-overlap construction, using exact integers."""
from collections import Counter
from itertools import combinations_with_replacement, combinations
from pathlib import Path
import hashlib
import json


def gaps(row):
    return {b - a for a, b in combinations(sorted(row), 2)}


def row(m):
    # The independent digit part uses a radix larger than every coefficient
    # in the expansion of a difference of three constructed sites.
    powers = [16 * 32**j for j in range(3 * (m + 1))]
    spacing = 256 * powers[-1]
    levels = [tuple((i + 3) * spacing + powers[3*i+k] for k in range(3))
              for i in range(m + 1)]
    base = [x for level in levels for x in level]
    extra = []
    claimed = set()
    for (x,y,z), (X,Y,Z) in zip(levels,levels[1:]):
        extra.extend([x+y-X-1,Y+Z-z+1])
        claimed.update([X-x,X-y,Y-z,Z-z])
    ambient = base + extra
    triples = [sum(t) for t in combinations_with_replacement(ambient, 3)]
    assert len(triples) == len(set(triples))
    E, D = gaps(base), gaps(ambient)
    assert 1 not in D and len(claimed) == 4*m
    overlap = {e for e in E if e+1 in D}
    assert claimed <= overlap and 3*len(overlap) <= 4*len(base)
    assert all(e+1 in D for e in claimed)
    return dict(layers=m+1, source=len(base), ambient=len(ambient),
                ordered_positive_overlap=len(overlap), predicted=4*m,
                unique_unordered_triple_sums=len(triples))


def audit(row):
    assert len({sum(t) for t in combinations_with_replacement(row,3)}) == len(row)*(len(row)+1)*(len(row)+2)//6
    D = gaps(row)
    native = D | {-d for d in D}
    result = []
    for F in [row[:9], row[::2], row[:15], row]:
        E = gaps(F)
        bins = Counter(d-e for e in E for d in D if d!=e)
        assert max(bins[t] for t in native) <= len(F)
        assert 3*max(bins.values()) <= 4*len(F)
        self_bins = Counter(d-e for e in E for d in E if d!=e)
        assert max(self_bins.values()) <= len(F)
        result.append(dict(size=len(F),ambient=len(row),
                           max_native=max(bins[t] for t in native),
                           max_nonnative=max(v for t,v in bins.items() if t not in native),
                           max_self=max(self_bins.values())))
    return result


if __name__ == '__main__':
    A=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]
    print(json.dumps(dict(script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          ordinary_rows=[row(m) for m in (1,2,3,5,8,13,21)],
                          prescribed_source_subsets=audit(A)),indent=2))
