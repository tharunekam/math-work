"""Compute the least odd sieving modulus for simultaneous even offsets around a prime square."""
import argparse
import json
from math import isqrt, prod
from pathlib import Path

def prime(q):
    return q >= 2 and all(q % n for n in range(2, isqrt(q)+1))

def optimum(B):
    offsets = [d for d in range(-B, B+1) if d and d % 2 == 0]
    n = len(offsets)
    full = (1 << n)-1
    # Outside the interval of differences a prime covers at most one offset.
    # n possible smaller replacements per offset suffice because every prime in
    # a minimal cover must have an offset covered exclusively by that prime.
    choices = []
    counts = [0]*n
    q = 3
    while q <= 2*B or min(counts) < n:
        if prime(q):
            rows = []
            for u in range(1, (q+1)//2):
                mask = sum(1 << j for j,d in enumerate(offsets) if (u*u+d) % q == 0)
                if mask:
                    rows.append((u,mask))
                    for j in range(n):
                        counts[j] += (mask >> j) & 1
            if rows:
                choices.append((q,rows))
        q += 2
    # Keep at most one residue per prime. An entry is the smallest product
    # attaining exactly the given union among the primes considered so far.
    states = {0:1}
    for p, rows in choices:
        updated = states.copy()
        ceiling = states.get(full)
        for mask, cost in states.items():
            weight = cost*p
            if ceiling is not None and weight >= ceiling:
                continue
            for _, r in rows:
                covered = mask | r
                if covered not in updated or weight < updated[covered]:
                    updated[covered] = weight
        states = updated
    best = states[full]
    support = [(p,rows) for p,rows in choices if best % p == 0]
    assert best == prod(p for p,_ in support)
    def recover(i, mask):
        if i == len(support):
            return [] if mask == full else None
        p, rows = support[i]
        for u, r in rows:
            path = recover(i+1,mask | r)
            if path is not None:
                return [(p,u)]+path
        return None
    witness = recover(0,0)
    assert witness is not None
    return dict(radius=B,minimum=best,prime_bound=q-2,prime_choices=witness)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radius", type=int, required=True)
    parser.add_argument("--expected", type=Path)
    args = parser.parse_args()
    result = optimum(args.radius)
    if args.expected:
        expected = next(v for v in json.loads(args.expected.read_bytes()) if v["radius"]==args.radius)
        assert result["minimum"] == expected["minimum"]
        assert result["prime_bound"] == expected["bound"]
    print(json.dumps(result))
