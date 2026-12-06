"""Build exact finite Sidon examples for the W876 dyadic packing experiment.

Run with "sidon 28" to check the full union or "blocks 30" to check the
weaker disjoint within-block property. --coordinates prints the witnesses.
The coordinate digest uses compact JSON of the sorted blocks, with no newline.
"""
import argparse
import hashlib
import json
from itertools import chain, combinations
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ruler(length):
    """Use a quadratic modular ruler in the block, in a fixed affine order."""
    p = isqrt(length // 2)
    while p >= 3 and not prime(p):
        p -= 1
    if p < 3:
        return range(length)
    stride = max(1, p * 233 // 377)
    assert gcd(stride, p) == 1
    indices = ((stride * k) % p for k in range(p))
    return (2 * p * i + i * i % p for i in indices)


def target_size(j):
    n = 1 << j
    return isqrt((n - 1) // ((j + 1) ** 2)) + 1


def build(last, mode):
    used = set()
    prefix = []
    blocks = []
    for j in range(last + 1):
        start = 1 << j
        block = []
        # A cyclic translation at j=28 lets the global construction retain 565 points.
        # Only within-block differences are required in "blocks" mode.
        shift = start // 5 if mode == "sidon" and j == 28 else 0
        for offset in ruler(start):
            point = start + (offset + shift) % start
            if mode == "sidon" and any(point - a in used for a in prefix):
                continue
            within = [abs(point - a) for a in block]
            if any(d in used for d in within):
                continue
            new = set(chain(within, (point - a for a in prefix))) if mode == "sidon" else set(within)
            expected = len(block) + (len(prefix) if mode == "sidon" else 0)
            if len(new) != expected:
                continue
            used.update(new)
            block.append(point)
            if len(block) == target_size(j):
                break
        if len(block) < target_size(j):
            return blocks, j, len(block)
        blocks.append(sorted(block))
        if mode == "sidon":
            prefix.extend(block)
    return blocks, None, None


def verify(blocks, mode):
    seen = set()
    spectra = []
    points = []
    for j, block in enumerate(blocks):
        assert sorted(set(block)) == block
        assert all(2**j <= a < 2**(j + 1) for a in block)
        assert 2**j <= len(block)**2 * (j + 1)**2
        spectrum = set()
        for a, b in combinations(block, 2):
            difference = b - a
            assert difference not in seen
            seen.add(difference)
            spectrum.add((difference & -difference).bit_length() - 1)
        spectra.append(spectrum)
        points.extend(block)
    within_count = len(seen)
    if mode == "sidon":
        # Enumerate every unordered pair afresh, including cross-block pairs.
        seen.clear()
        for a, b in combinations(points, 2):
            assert b - a not in seen
            seen.add(b - a)
        assert len(seen) == len(points) * (len(points) - 1) // 2
    digest = hashlib.sha256(json.dumps(blocks, separators=(",", ":")).encode()).hexdigest()
    return {
        "last_verified_block": len(blocks) - 1,
        "block_sizes": [len(b) for b in blocks],
        "total_points": len(points),
        "distinct_within_block_differences": within_count,
        "distinct_differences_checked": len(seen),
        "maximum_blocks_sharing_a_valuation": max(
            (sum(i in s for s in spectra) for i in range(len(blocks))), default=0),
        "coordinates_sha256": digest,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["sidon", "blocks"])
    parser.add_argument("last", type=int)
    parser.add_argument("--coordinates", action="store_true")
    args = parser.parse_args()
    blocks, failed, got = build(args.last, args.mode)
    output = verify(blocks, args.mode)
    output.update(mode=args.mode, attempted_through=args.last,
                  first_underfilled=failed, underfilled_size=got)
    if args.coordinates:
        output["coordinates"] = blocks
    print(json.dumps(output, indent=2))
