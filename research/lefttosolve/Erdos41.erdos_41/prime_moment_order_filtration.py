"""Exact order thresholds for prime-field moment charts of codimension at most two."""
import argparse
import collections
import itertools
import json
import math


def least_balanced_mass(residues, p):
    residues = sorted(residues)
    total = sum(residues)
    assert total % p == 0
    switch = len(residues) - total // p
    lifted = residues[:switch] + [x - p for x in residues[switch:]]
    assert sum(lifted) == 0
    return sum(max(0, x) for x in lifted)


def spectrum(p):
    assert p >= 7 and all(p % d for d in range(2, math.isqrt(p) + 1))
    squares = {x*x % p for x in range(p)}
    nonsquare = next(x for x in range(1, p) if x not in squares)
    options = []
    for a in (1, nonsquare):
        for b in range(p):
            val = least_balanced_mass([(a*x*x+b) % p for x in range(p)], p)
            options.append((val, a, b))
    quad, a, b = min(options)
    linear = (p*p-1)//8
    limits = [(0, p-1), (1, linear), (2, quad)]
    stages = []
    for s in sorted(set(v for _, v in limits)):
        degree = max(k for k, v in limits if v <= s)
        if not stages or stages[-1][1] != degree:
            stages.append([s, degree, p-2-degree])
    return dict(p=p, quadratic=quad, linear=linear, witness=[a,b], stages=stages)


def brute_first(p, h, s):
    found = {}
    seen = {}
    for tup in itertools.combinations_with_replacement(range(p), s):
        sig = tuple(sum(pow(x, j, p) for x in tup) % p for j in range(1, h+1))
        for old in seen.get(sig, []):
            c = collections.Counter(tup)
            c.subtract(old)
            vals = [c[x] % p for x in range(p)]
            if any(vals):
                deg = 0
                while len(set(vals)) != 1:
                    vals = [(vals[(i+1) % p] - vals[i]) % p for i in range(p)]
                    deg += 1
                    assert deg < p
                found[deg] = True
        seen.setdefault(sig, []).append(tup)
    return sorted(found)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=211)
    args = ap.parse_args()
    rows = [spectrum(p) for p in range(7, args.limit+1)
            if all(p % d for d in range(2, math.isqrt(p)+1))]
    assert brute_first(7, 3, 3) == []
    assert brute_first(7, 3, 4) == [2]
    assert brute_first(7, 4, 5) == []
    assert brute_first(7, 4, 6) == [0, 1]
    print(json.dumps({"method":"exact balanced lifts, independent unordered-sum checks in F7", "rows":rows},indent=2))
