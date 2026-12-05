"""Integer checks for the multiscale Sidon inequality and signed-model escape."""

from fractions import Fraction
from itertools import combinations
import json

from verify_lag_variance import parameters


def check_weights(k):
    for h in range(1, k):
        h12 = h * (h * h - 1)
        for j in range(1, k):
            # Six times the doubled centered-rank coefficient, to clear denominators.
            weighted = 0
            for d in range(1, h + 1):
                crossings = min(j, k - d) - max(0, j - d)
                assert crossings == d - max(0, d - j) - max(0, d + j - k)
                weighted += (2 * d - h - 1) * crossings
            assert 6 * weighted <= h12


def check_ruler(marks):
    k = len(marks)
    lags = [[marks[i + d] - marks[i] for i in range(k - d)]
            for d in range(1, k)]
    if len(set(x for seq in lags for x in seq)) != k * (k - 1) // 2:
        return 0
    n = marks[-1] - marks[0]
    denom = k - 1
    # Scaled positional residuals at intercept zero. Increments are translation-free.
    residual = [denom * a - n * i for i, a in enumerate(marks)]
    spread = k * sum(x * x for x in residual) - sum(residual) ** 2
    assert spread >= 0
    energy = 0
    length = 0
    for h, seq in enumerate(lags, start=1):
        energy += sum((denom * x - n * h) ** 2 for x in seq)
        length += len(seq)
        left = 2 * denom ** 2 * length * (length ** 2 - 1)
        main = n ** 2 * (2 * k + 3 * h - 1) * h * (h ** 2 - 1)
        assert left <= main + 24 * energy
        assert k * energy <= 4 * h * spread
        if n <= k * denom:
            delta = Fraction(k * denom - n, denom)
            step = Fraction(n, denom)
            e = Fraction(energy, k * h * denom ** 2)
            assert (k + step) * delta / k <= (
                3 * h + 1 + (1 + 12 * e) / (k * h * h))
    return len(lags)


def two_lag_deficit(k):
    amplitude, step, _, _ = parameters(k)
    size = 2 * k - 3
    variance = (Fraction((k - 1) * (k - 2), size) * step ** 2
                + (2 * size - Fraction(10, size)) * amplitude ** 2)
    required = Fraction(size * (size * size - 1), 12)
    return required - variance


def main():
    for k in range(2, 35):
        check_weights(k)
    sidon_count = 0
    scale_count = 0
    for k in range(2, 18):
        for marks in combinations(range(17), k):
            scales = check_ruler(marks)
            if scales:
                sidon_count += 1
                scale_count += scales
    deficits = {}
    for k in (256, 1024, 4096, 16384, 65536, 262144):
        deficit = two_lag_deficit(k)
        assert deficit > 0
        deficits[k] = str(deficit)
    print(json.dumps(dict(interval=[0, 16], sidon_sets=sidon_count,
                          ruler_scale_pairs=scale_count, weights_max_k=34,
                          signed_model_two_lag_deficits=deficits), indent=2))


if __name__ == "__main__":
    main()
