"""Check the sharp spectral-gap classification by complete finite pair comparisons."""

import json
from itertools import combinations, combinations_with_replacement
from math import comb


def normalize(points):
    ordered = sorted(points)
    source = tuple(x - ordered[0] for x in ordered)
    reflected = tuple(source[-1] - x for x in reversed(source))
    return min(source, reflected)


def b3_orbits(m, span):
    # Masks record elements, two-sums and three-sums, each allowing repetition.
    def extend(a, mask, two, three):
        if len(a) == m:
            yield normalize(a)
            return
        for x in range(a[-1] + 1, span + 2 - m + len(a)):
            updated = three | (two << x) | (mask << (2 * x)) | (1 << (3 * x))
            if updated.bit_count() != comb(len(a) + 3, 3):
                continue
            yield from extend(
                (*a, x), mask | (1 << x), two | (mask << x) | (1 << (2 * x)), updated
            )

    return sorted(set(extend((0,), 1, 1, 1)))


def difference_mask(a):
    return sum(1 << (y - x) for x, y in combinations(a, 2))


def replacements(a, known):
    generated = set()
    for x, y in combinations(a, 2):
        for c in a:
            if c in (x, y) or x + y - c in a:
                continue
            b = normalize((set(a) - {c}) | {x + y - c})
            if b in known:
                generated.add(b)
    return generated


def scan(m, span):
    orbit = b3_orbits(m, span)
    known = set(orbit)
    for a in orbit:
        assert len({sum(t) for t in combinations_with_replacement(a, 3)}) == comb(m + 2, 3)
    masks = list(map(difference_mask, orbit))
    assert all(mask.bit_count() == comb(m, 2) for mask in masks)
    predicted = [replacements(a, known) for a in orbit]
    equality_pairs = 0
    minimum = None
    for i, a in enumerate(orbit):
        for j in range(i):
            b = orbit[j]
            e = (masks[i] & ~masks[j]).bit_count()
            minimum = e if minimum is None else min(minimum, e)
            assert e >= m - 3
            assert (e == m - 3) == (b in predicted[i]) == (a in predicted[j])
            equality_pairs += int(e == m - 3)
    return {"size": m, "maximum_span": span, "orbits": len(orbit),
            "incongruent_pairs": comb(len(orbit), 2), "minimum_e": minimum,
            "pairs_at_equality": equality_pairs}


if __name__ == "__main__":
    for m, span in [(4, 25), (5, 35), (6, 55)]:
        print(json.dumps(scan(m, span), sort_keys=True), flush=True)
