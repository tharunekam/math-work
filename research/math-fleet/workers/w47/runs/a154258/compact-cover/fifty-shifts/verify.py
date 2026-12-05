"""Independently check minimal height of the four admissible fifty-shift sets."""
import json
import sys
from math import isqrt


def enumerate_shifts(bound, parity, fixed):
    fib = [0, 1]
    while fib[-1] <= bound:
        fib.append(fib[-1] + fib[-2])
    values = set()
    for i in range(2, len(fib)):
        targets = (2,) if fixed else range(2, len(fib))
        for j in targets:
            value = fib[i] + fib[j] ** 2
            if value > bound:
                break
            if (fib[i] % 2 or fib[j] % 2) and (value + 1) % 2 == parity:
                values.add(value)
    return fib, values


def verify(case):
    h = int(case["minimalMaximumShift"])
    fib, pool = enumerate_shifts(h, case["inputParity"], case["requireT2"])
    primes = [p for p in range(2, 51) if all(p % d for d in range(2, isqrt(p) + 1))]
    chosen = set()
    for value, i, j in case["upper"]["chosen"]:
        v = int(value)
        assert i >= 2 and j >= 2 and (not case["requireT2"] or j == 2)
        assert (fib[i] % 2 or fib[j] % 2) and v == fib[i] + fib[j] ** 2
        assert v in pool
        chosen.add(v)
    assert len(chosen) == 50 and max(chosen) == h
    assert all(len({v % p for v in chosen}) < p for p in primes)
    assert pool.remove(h) is None and len(pool) == case["priorCount"]
    nodes = 0

    def impossible(remaining, pos):
        nonlocal nodes
        nodes += 1
        if len(remaining) < 50:
            return True
        if pos == len(primes):
            return False
        p = primes[pos]
        occupied = {v % p for v in remaining}
        if len(occupied) < p:
            return impossible(remaining, pos + 1)
        return all(impossible({v for v in remaining if v % p != a}, pos + 1)
                   for a in range(p))

    assert impossible(pool, 0)
    return dict(parity=case["inputParity"], fixed_t2=case["requireT2"], 
                minimum_maximum=str(h), exact_lower_search_nodes=nodes,
                admissible_shifts=50)


if __name__ == "__main__":
    with open(sys.argv[1]) as source:
        print(json.dumps([verify(c) for c in json.load(source)], indent=2))
