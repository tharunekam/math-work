"""Check exact orientations in integer B3 sets and the corresponding finite Fourier identity."""

import hashlib
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

import numpy as np


def is_b3(points, modulus=None):
    sums = [sum(triple) for triple in combinations_with_replacement(points, 3)]
    if modulus is not None:
        sums = [value % modulus for value in sums]
    return len(sums) == len(set(sums))


def check_integer_chains():
    sizes = Counter()
    orientations = 0
    signed_total = 0
    fingerprint = hashlib.sha256()

    for size in range(3, 6):
        for points in combinations(range(16), size):
            if not is_b3(points):
                continue
            sizes[size] += 1
            pair_sums = {a + b for a, b in combinations_with_replacement(points, 2)}
            for a, b, c in permutations(points, 3):
                t, u = b - a, c - b
                forward = {s for s in pair_sums if s + t in pair_sums and s + t + u in pair_sums}
                reverse = {s for s in pair_sums if s + u in pair_sums and s + t + u in pair_sums}
                assert forward == {a + point for point in points}
                assert reverse == {a + b}
                orientations += 1
                signed_total += len(forward) - len(reverse)
                line = f"{points}/{t}/{u}/{sorted(forward)}/{sorted(reverse)}\n"
                fingerprint.update(line.encode())

    return {
        "support_range": [0, 15],
        "verified_B3_sets": dict(sizes),
        "ordered_triples": orientations,
        "total_forward_minus_reverse": signed_total,
        "exact_chain_output_sha256": fingerprint.hexdigest(),
    }


def fourier_example(points, modulus):
    assert is_b3(points, modulus)
    size = len(points)
    support = np.zeros(modulus)
    support[points] = 1
    sums = sorted({(a + b) % modulus for a, b in product(points, repeat=2)})
    sum_support = np.zeros(modulus)
    sum_support[sums] = 1
    frequencies = np.arange(modulus)

    def bispectrum(indicator):
        transform = np.fft.fft(indicator)
        lhs = transform[(-frequencies) % modulus, None]
        mid = transform[(frequencies[:, None] - frequencies) % modulus]
        rhs = transform[None, :]
        return lhs * mid * rhs

    def antisymmetric_counts(indicator):
        items = np.flatnonzero(indicator).tolist()
        counts = Counter(
            ((y - x) % modulus, (z - y) % modulus)
            for x, y, z in product(items, repeat=3)
        )
        return np.array([
            [counts[t, u] - counts[u, t] for u in range(modulus)] for t in range(modulus)
        ])

    small = antisymmetric_counts(support)
    large = antisymmetric_counts(sum_support)
    target = size * (size - 1) ** 2 * (size - 2)
    inner_product = int(np.sum(small * large))
    assert inner_product == 2 * target
    assert not np.any(small * (large - (size - 1) * small))
    assert int(np.sum(small * small)) == 2 * size * (size - 1) * (size - 2)

    mean = np.sum(bispectrum(support).imag * bispectrum(sum_support).imag) / modulus**2
    assert abs(mean - target / 2) < 1e-8
    transform = np.fft.fft(support)
    assert np.allclose(
        2 * np.fft.fft(sum_support),
        transform**2 + transform[(2 * frequencies) % modulus],
    )
    return {
        "A": points,
        "modulus": modulus,
        "antisymmetric_inner_product": inner_product,
        "mean_imaginary_bispectrum_product": round(mean, 8),
        "energy_D_S": int(np.sum(large * large)),
        "forced_energy": 2 * size * (size - 1) ** 3 * (size - 2),
    }


if __name__ == "__main__":
    report = check_integer_chains()
    report["Fourier_checks"] = [
        fourier_example(points, modulus)
        for points, modulus in [([0, 1, 4, 13], 47), ([0, 2, 7, 23], 73), ([0, 1, 4, 13, 40], 127)]
    ]
    print(json.dumps(report, indent=2))
