"""Exact finite Sidon image of the verified 114 dyadic blocks."""

from hashlib import sha256
from itertools import combinations_with_replacement
import json

from review_bands import BANDS, certificate, required_count, seed


LAST = 113
C = 451


def tag(j):
    return j if j % 2 == 0 else -j


def encoded(a):
    assert 1 <= a < 1 << (LAST + 1)
    return C*a + tag(a.bit_length()-1)


def decode(z):
    lower = 2*min(tag(j) for j in (LAST-1, LAST))
    tags = lower + (z-lower) % C
    ordinary = (z-tags)//C
    t = ordinary.bit_length() - 1
    labels = []
    for i in range(max(0, t-1), min(t, LAST)+1):
        other_tag = tags - tag(i)
        other = abs(other_tag)
        if other <= i and tag(other) == other_tag:
            labels.append((other, i))
    assert len(labels) == 1
    return ordinary, labels[0]


def evaluate():
    tags = [tag(j) for j in range(LAST+1)]
    assert (min(tags), max(tags), C) == (-113, 112, 2*(max(tags)-min(tags))+1)
    seed_blocks = seed()
    prefix, rows, samples = 0, [], []
    old_width = max(block[-1]-block[0] for block in seed_blocks)
    blocks = []
    for j, values in enumerate(seed_blocks):
        blocks.append((j, len(values), values.__getitem__))
    certs = {}
    for first, last, prime in BANDS:
        certificate(prime, certs)
        total_used, band_width = 0, 0
        assert prime > old_width
        for j in range(first, last+1):
            count = required_count(j)
            start = total_used
            total_used += count
            assert total_used <= prime

            def offset(i, start=start, prime=prime):
                return 2*prime*i + pow(start+i, 2, prime) - pow(start, 2, prime)

            span = offset(count-1)
            assert 0 <= span <= 2*prime*(count-1)+prime-1 < 1 << j
            band_width = max(band_width, span)
            blocks.append((j, count, offset))
        old_width = max(old_width, band_width)
    for j, count, offset in blocks:
        assert count == required_count(j) and offset(0) == 0
        prefix += count
        original_max = (1 << j) + offset(count-1)
        maximum = encoded(original_max)
        if rows:
            assert rows[-1]["coded_endpoint"] < encoded(1 << j)
        rows.append({"j": j, "count": count, "prefix": prefix,
                     "span": offset(count-1), "original_endpoint": original_max,
                     "coded_endpoint": maximum})
        selected = (range(count) if j <= 35 else
                    sorted({0, 1, count//2, count-2, count-1}))
        for i in selected:
            a = (1 << j) + offset(i)
            assert a.bit_length()-1 == j
            samples.append((a, j, encoded(a)))
    sums = set()
    for (a, i, x), (b, j, y) in combinations_with_replacement(samples, 2):
        z = x + y
        assert z not in sums
        sums.add(z)
        assert decode(z) == (a+b, (i, j))
    assert len(rows) == 114 and prefix == 27506351319845
    assert rows[-1]["coded_endpoint"] == 4683451957576667716005519575971422135
    assert rows[-1]["count"] == 7705468942187
    digest = sha256(json.dumps(rows, separators=(",", ":"), sort_keys=True).encode()).hexdigest()
    return {"complete_blocks_explicitly_enumerated": 36, "early_points": rows[35]["prefix"],
            "sample_points": len(samples), "sample_pair_sums": len(sums),
            "rows_digest_sha256": digest, "example_prefixes": [rows[j] for j in (22,28,41,66,113)]}


if __name__ == "__main__":
    print(json.dumps(evaluate(), indent=2))
