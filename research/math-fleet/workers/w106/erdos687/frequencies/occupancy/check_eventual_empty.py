"""Verify the binomial-moment formula and the sparse 21-to-231 comparison."""

from itertools import combinations
from math import comb, gcd, isqrt, prod


def direct_histogram(modulus, sites, width):
    units = [gcd(a, modulus) == 1 for a in range(modulus)]
    counts = [0] * (width + 1)
    for a in range(modulus):
        counts[sum(units[(a + x) % modulus] for x in sites)] += 1
    return counts


def binomial_totals(counts):
    return [sum(comb(k, j) * counts[k] for k in range(j, len(counts)))
            for j in range(len(counts))]


def invert(totals):
    return [sum((-1) ** (j - k) * comb(j, k) * totals[j]
                for j in range(k, len(totals))) for k in range(len(totals))]


def moment_lift(counts, primes):
    return invert([value * prod(q - j for q in primes)
                   for j, value in enumerate(binomial_totals(counts))])


def bin_lift(counts, prime):
    return [(prime - k) * value
            + ((k + 1) * counts[k + 1] if k + 1 < len(counts) else 0)
            for k, value in enumerate(counts)]


def verify_shapes():
    checked = 0
    width = 4
    for n in range(1, 13):
        for size in range(width + 1):
            for sites in combinations(range(width), size):
                initial = direct_histogram(n, sites, width)
                for primes in ((), (5,), (7,), (5, 7)):
                    factor = prod(primes)
                    if gcd(n, factor) == 1:
                        lifted = moment_lift(initial, primes)
                        assert lifted == direct_histogram(n * factor, sites, width)
                        checked += 1
    return checked


def verify_hinge_identities(width):
    # Point masses span all histograms, so this tests both basis changes.
    for k in range(width + 1):
        for j in range(2, width + 1):
            actual = sum(comb(t - 1, j - 2) * max(k - t, 0)
                         for t in range(j - 1, width))
            assert actual == comb(k, j)
        for t in range(1, width + 1):
            actual = sum((-1) ** (j - t - 1) * comb(j - 2, t - 1) * comb(k, j)
                         for j in range(t + 1, width + 1))
            assert actual == max(k - t, 0)


def classify_interval_steps():
    counts = {"equal": 0, "already": 0, "eventual": 0, "impossible": 0}
    exceptional = {}
    for n in range(1, 61):
        for p in (3, 5, 7, 11, 13, 17, 19, 23):
            if n % p == 0:
                continue
            old = direct_histogram(n, range(p - 1), p)
            new = direct_histogram(n * p, range(p), p)
            scaled = [b - p * a for a, b in zip(old, new)]
            moments = binomial_totals(scaled)
            assert moments[:2] == [0, 0]
            if not any(moments):
                status = "equal"
            elif all(sum((k - t) * scaled[k] for k in range(t + 1, p + 1)) >= 0
                     for t in range(1, p)):
                status = "already"
            else:
                end = max(j for j, d in enumerate(moments) if d)
                status = ("eventual" if all(d > 0 for d in moments[2:end + 1])
                          else "impossible")
                exceptional[n, p] = status
            counts[status] += 1
    assert counts == {"equal": 105, "already": 316, "eventual": 1, "impossible": 1}
    assert exceptional == {(21, 11): "eventual", (42, 23): "impossible"}
    return counts


def verify_obstruction():
    old = direct_histogram(42, range(22), 23)
    new = direct_histogram(966, range(23), 23)
    assert old[4:9] == [0, 4, 24, 12, 2]
    assert new[4:9] == [10, 138, 429, 344, 45]
    differences = [b - 23 * a
                   for a, b in zip(binomial_totals(old), binomial_totals(new))]
    assert differences == [0, 0, 75, 364, 705, 680, 325, 60, -1] + [0] * 15


def verify_sparse_step():
    old = direct_histogram(21, range(10), 11)
    new = direct_histogram(231, range(11), 11)
    original_old, original_new = old, new
    differences = [b - 11 * a
                   for a, b in zip(binomial_totals(old), binomial_totals(new))]
    assert differences == [0, 0, 18, 94, 199, 216, 124, 34, 3, 0, 0, 0]
    # Coefficients of the elementary symmetric terms of degree m in 1/q.
    coefficients = [sum((-1) ** j * d * (-j) ** m
                        for j, d in enumerate(differences)) for m in range(7)]
    assert coefficients == [0, 0, 0, 0, -24, 2400, -55560]

    primes = (13, 17, 19, 23, 29, 31)
    gaps = [0]
    for n, q in enumerate(primes, 1):
        old, new = bin_lift(old, q), bin_lift(new, q)
        assert old == moment_lift(original_old, primes[:n])
        assert new == moment_lift(original_new, primes[:n])
        gaps.append(new[0] - 11 * old[0])
    assert all(3779 % divisor for divisor in range(2, isqrt(3779) + 1))
    for q in (31, 3769, 3779, 3793):
        selected = primes[:5] + (q,)
        left = moment_lift(original_old, selected)[0]
        right = moment_lift(original_new, selected)[0]
        assert right - 11 * left == 24 * (3779 - q)
    assert gaps == [0, 0, 0, 0, -24, -24, 89952]
    assert (sum(old), old[0], sum(new), new[0]) == (
        1823277183, 234048, 20056049013, 2664480)
    hinges = [sum((k - t) * (new[k] - 11 * old[k])
                  for k in range(t + 1, len(old))) for t in range(len(old))]
    assert hinges == [0, 89952, 5936784, 70168116, 260340028, 340659275,
                      142254090, 10758825, 0, 0, 0, 0]
    return gaps, hinges


if __name__ == "__main__":
    print("Interval prime insertions:", classify_interval_steps())
    verify_obstruction()
    verify_hinge_identities(32)
    print(f"{verify_shapes()} shape/modulus/prime-set histograms verified by gcd")
    gaps, hinges = verify_sparse_step()
    print("Scaled empty differences:", gaps)
    print("Scaled hinge differences after six primes:", hinges)
