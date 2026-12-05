"""Exhaustive replay for opposite-cubic collisions over small odd prime fields.

Reports the number of ordered sextuples, the largest two-coordinate discrepancy
from q, and (q<=19) the exact largest modular B3 thinning in this example.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product


def irreducible_cubic(q):
    for a, b, c in product(range(q), repeat=3):
        if all(((x + a) * x * x + b * x + c) % q for x in range(q)):
            return a, b, c
    raise ValueError("No irreducible cubic found")


def replay(q):
    m = irreducible_cubic(q)
    split = {}
    for r, s, t in combinations_with_replacement(range(q), 3):
        coefficients = (-(r + s + t) % q, (r*s + s*t + t*r) % q, -r*s*t % q)
        split[coefficients] = tuple(sorted(set(permutations((r, s, t)))))
    same, cross = Counter(), Counter()
    masks = set()
    total = 0
    for f, xs in split.items():
        g = tuple((2*mi-fi) % q for mi, fi in zip(m, f))
        ys = split.get(g, ())
        if not ys:
            continue
        assert set(xs[0]).isdisjoint(ys[0])
        if q <= 19:
            masks.add(sum(1 << i for i in set(xs[0]+ys[0])))
        for x in xs:
            same[x[:2]] += len(ys)
            for y in ys:
                cross[x[0], y[0]] += 1
        total += len(xs)*len(ys)
    same_error = max(abs(same[r,s]-q) for r,s in product(range(q), repeat=2))
    cross_error = max(abs(cross[r,s]-q) for r,s in product(range(q), repeat=2))
    if q > 19:
        return m, total, same_error, cross_error, None
    contains_collision = bytearray(1 << q)
    for mask in masks:
        contains_collision[mask] = 1
    for i in range(q):
        step = 1 << i
        for start in range(0, 1 << q, 2*step):
            for j in range(start, start+step):
                contains_collision[j+step] |= contains_collision[j]
    largest = max(i.bit_count() for i,v in enumerate(contains_collision) if not v)
    return m, total, same_error, cross_error, largest


if __name__ == "__main__":
    print("q | coefficients of m after leading 1 | ordered T | max same error | max cross error | max thinning")
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 43, 61):
        print(q, *replay(q), sep=" | ")
