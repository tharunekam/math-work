"""Independent review of the four bands specified in band-rulers.md."""

from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import gcd, prod
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
BANDS = [(23, 28, 67), (29, 41, 3067), (42, 66, 6860389),
         (67, 113, 27506344456337)]


def required_count(j):
    def enough(k):
        return (k * (j + 2)**2)**2 >= 1 << j

    low, high = 0, 1
    while not enough(high):
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if enough(middle):
            high = middle
        else:
            low = middle
    assert not enough(high - 1) and enough(high)
    return high


def seed():
    old_differences = set()
    blocks = []
    for j in range(23):
        offsets = []
        candidate = 0
        while len(offsets) < required_count(j):
            assert candidate < 1 << j
            possible = offsets + [candidate]
            sums = [a + b for a, b in combinations_with_replacement(possible, 2)]
            differences = {b - a for a, b in combinations(possible, 2)}
            if len(set(sums)) == len(sums) and differences.isdisjoint(old_differences):
                offsets = possible
            candidate += 1
        old_differences.update(b - a for a, b in combinations(offsets, 2))
        blocks.append(offsets)
    return blocks


def factors(n):
    result = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1 if d == 2 else 2
    return result + ([n] if n > 1 else [])


def certificate(n, cache):
    if n in cache:
        return
    if n == 2:
        cache[n] = {"base": True}
        return
    fac = factors(n - 1)
    assert prod(fac) == n - 1
    for prime in set(fac):
        certificate(prime, cache)
    for g in range(2, n):
        if pow(g, n - 1, n) == 1 and all(
            gcd(pow(g, (n-1)//p, n) - 1, n) == 1 for p in set(fac)
        ):
            cache[n] = {"witness": g, "factors_with_multiplicity": fac}
            return
    raise AssertionError("No Lucas primality certificate")


def review():
    blocks = seed()
    old_width = max(b[-1] - b[0] for b in blocks)
    assert old_width == 29
    certificates, band_rows = {}, []
    for start, stop, p in BANDS:
        certificate(p, certificates)
        assert p > old_width
        offset, width = 0, old_width
        smallest_margin = None
        for j in range(start, stop + 1):
            k = required_count(j)
            next_offset = offset + k
            assert offset < next_offset <= p
            # Bound every run irrespective of both endpoints' low digits.
            upper = 2*p*(k-1) + p - 1
            margin = (1 << j) - upper
            assert margin > 0
            if smallest_margin is None or margin < smallest_margin:
                smallest_margin = margin
            b = next_offset - 1
            exact = 2*p*(k-1) + pow(b, 2, p) - pow(offset, 2, p)
            assert 0 <= exact <= upper
            width = max(width, exact)
            offset = next_offset
        band_rows.append({"first": start, "last": stop, "prime": p,
                          "earlier_maximum_span": old_width, "indices_used": offset,
                          "remaining_indices": p-offset, "maximum_span": width,
                          "minimum_margin_using_worst_low_digits": smallest_margin})
        old_width = width
    assert required_count(113) == 7705468942187
    sources = ["band-rulers.md", "band_rulers.py", "PrimeBlocks.lean", "WindowPacking.lean",
               "RulerBlocks.lean", "SeedBlocks.lean", "review_bands.py"]
    return {"source_sha256": {name: sha256((HERE/name).read_bytes()).hexdigest()
                              for name in sources},
            "scales": 114, "largest_block": required_count(113), "seed_maximum_span": 29,
            "seed_offset_sha256": sha256(json.dumps(blocks, separators=(",", ":")).encode()).hexdigest(),
            "bands": band_rows, "lucas_certificates": certificates,
            "scope": "Finite natural-number certificates for scales 0 through 113. "
                     "This review does not execute Lean or verify an infinite root proof."}


if __name__ == "__main__":
    print(json.dumps(review(), sort_keys=True, indent=2))
