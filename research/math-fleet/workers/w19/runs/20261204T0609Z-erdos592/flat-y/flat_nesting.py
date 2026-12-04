"""Finish-aware arbitrary-length nesting formulas for constant second profiles.

These constructors produce certificates directly, without target search.
The local verification imports the pre-existing independent profile checker.
"""
import sys
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'frontier'))
from gluing import verify_profiles


def maximum(values):
    return max(values, default=0)


def finish_tail_conditions(x, h, q, p):
    """A hosts the AC tail in gap q; B hosts its AB prefix in gap p."""
    return (bool(x) and 0 <= q < len(x) and 0 <= p < len(x)
            and maximum(x[:q]) <= x[0]
            and maximum(x[1:]) <= x[q]
            and h <= x[p]
            and maximum(x[p+1:]) <= h)


def finish_tail_schedule(x, h, q, p):
    x = tuple(x)
    assert finish_tail_conditions(x, h, q, p)
    m = len(x)
    w = [(0, 3, 0)]
    # B's BC prefix is unrestricted. Its p-th following gap hosts AB's prefix.
    for j in range(p + 1):
        w.append((1, 2, 0 if j == 0 else x[j-1]))
        w.append((2, 3 if j == p else 2, 0 if j == 0 else h))
    w.append((1, 3 if q == 0 else 1, x[p]))
    for i in range(1, q + 1):
        w.append((0, 3 if i == q else 1, x[i-1]))
        w.append((1, 3 if i == q else 1, h))
    # AC completes inside A's AB host gap q.
    if q == 0:
        for j in range(1, m + 1):
            w.append((0, 3 if j == m else 2, x[j-1]))
            if j < m:
                w.append((2, 1, h))
    else:
        for j in range(1, m):
            w.append((2, 1, h))
            w.append((0, 3 if j == m-1 else 2, x[j]))
    # The BC suffix fits inside one pending AB interval of height h.
    for j in range(p + 1, m):
        w.append((2, 2, h))
        w.append((1, 2, x[j]))
    # C may now finish. A still has its genuine AB suffix in general.
    for j in range(q + 1, m):
        w.append((1, 1, h))
        w.append((0, 1, x[j]))
    return tuple(w)


def self_check():
    certificates = 0
    covered = 0
    total = 0
    for length in range(1, 6):
        for x in product((1, 2, 3), repeat=length):
            for h in (1, 2, 3):
                found = False
                total += 1
                for q in range(length):
                    for p in range(length):
                        if finish_tail_conditions(x, h, q, p):
                            result = finish_tail_schedule(x, h, q, p)
                            verify_profiles(((x, (h,)*(length-1)),)*3, 3, result)
                            certificates += 1
                            found = True
                covered += found
    return {'profiles': total, 'covered': covered,
            'constructed_certificates_verified': certificates,
            'target_search_used': False,
            'scope': 'finish_tail_conditions only; not a full height-three theorem'}


if __name__ == '__main__':
    import json
    print(json.dumps(self_check()))
