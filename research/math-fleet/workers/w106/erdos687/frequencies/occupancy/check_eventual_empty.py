"""Verify the binomial-moment formula and the sparse 21-to-231 comparison."""

from itertools import combinations
from math import comb, gcd, prod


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
    assert gaps == [0, 0, 0, 0, -24, -24, 89952]
    assert (sum(old), old[0], sum(new), new[0]) == (
        1823277183, 234048, 20056049013, 2664480)
    hinges = [sum((k - t) * (new[k] - 11 * old[k])
                  for k in range(t + 1, len(old))) for t in range(len(old))]
    assert hinges == [0, 89952, 5936784, 70168116, 260340028, 340659275,
                      142254090, 10758825, 0, 0, 0, 0]
    return gaps, hinges


if __name__ == "__main__":
    print(f"{verify_shapes()} shape/modulus/prime-set histograms verified by gcd")
    gaps, hinges = verify_sparse_step()
    print("Scaled empty differences:", gaps)
    print("Scaled hinge differences after six primes:", hinges)
