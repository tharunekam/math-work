"""Compare the dyadic histogram with the existing integer event sweep."""
from collections import Counter
from math import comb
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "height6"))
from search_height6 import event_segments, weights


def volume(bits, budget):
    return sum(comb(bits, j) for j in range(min(bits, budget) + 1))


def histogram(s, l, w, m):
    upper = Counter()
    for c in range(m + 1):
        upper[volume(w, m - c)] += 2 * volume(s - l - 1, c)
    return upper


def exceeds(observed, upper):
    """Check domination of the number of bins at or above each weight."""
    for threshold in observed:
        attained = sum(n for b, n in observed.items() if b >= threshold)
        allowed = sum(n for b, n in upper.items() if b >= threshold)
        if attained > allowed:
            return True
    return False


def main():
    checked = 0
    strict = 0
    for s in range(1, 11):
        B = 1 << s
        for m in range(6):
            residuals = [e for e in range(m * B + 1)
                         if e // B + (e % B).bit_count() <= m]
            for w in range(s):
                segments = event_segments(residuals, 1 << w)
                for l in range(w, s):
                    D = 1 << l
                    upper = histogram(s, l, w, m)
                    for shift in sorted({0, D - 1}):
                        observed = weights(segments, D, shift)
                        assert not exceeds(observed, upper), (s, l, w, m, shift)
                        strict += observed != upper
                        checked += 1

    s, l, w, m = 5, 4, 4, 2
    B = 1 << s
    residuals = [e for e in range(m * B + 1)
                 if e // B + (e % B).bit_count() <= m]
    half_shift = weights(event_segments(residuals, 1 << w), 1 << l, 1 << (l - 1))
    upper = histogram(s, l, w, m)
    assert half_shift == {11: 1, 8: 1, 7: 1, 5: 1, 1: 2}
    assert upper == {11: 2, 5: 2, 1: 2}
    assert exceeds(half_shift, upper)
    print(f"{checked} aligned sweeps dominated, {strict} strictly. Half-shift counterexample confirmed.")


if __name__ == "__main__":
    main()
