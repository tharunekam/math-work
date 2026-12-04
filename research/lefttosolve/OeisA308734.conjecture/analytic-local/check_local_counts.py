"""Enumerate root and exponent classes to check the local density formulas."""

from collections import Counter
from fractions import Fraction
from math import lcm


def eventual_cycle(base, modulus):
    positions = {}
    residues = []
    value = 1
    while value not in positions:
        positions[value] = len(residues)
        residues.append(value)
        value = value * base % modulus
    return residues[positions[value]:]


def norm_counts(modulus):
    squares = Counter(x * x % modulus for x in range(modulus))
    counts = Counter()
    for r, nr in squares.items():
        for s, ns in squares.items():
            counts[(r + s) % modulus] += nr * ns
    return counts


def direct(modulus, u, v, g=9, h=25):
    roots = norm_counts(modulus)
    xs = eventual_cycle(g, modulus)
    ys = eventual_cycle(h, modulus)
    offsets = Counter((u * x + v * y) % modulus for x in xs for y in ys)
    denom = modulus * len(xs) * len(ys)
    return [Fraction(sum(mult * roots[(n - offset) % modulus] for offset, mult in offsets.items()), denom)
            for n in range(modulus)]


def valuation(x, p):
    if x == 0:
        raise ValueError("valuation needs a nonzero integer")
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def normalized_norm(t, q, e):
    t %= q ** e
    if t == 0:
        return Fraction(1, q) if e % 2 else Fraction(1)
    return Fraction(0) if valuation(t, q) % 2 else Fraction(q + 1, q)


def predicted(n, u, v, primes, g=9, h=25):
    order = 1
    depth = {}
    for q, _ in primes:
        if q == 3:
            depth[q] = valuation(h - 1, q)
        else:
            i = len(eventual_cycle(g, q))
            j = len(eventual_cycle(h, q))
            order = lcm(order, i, j)
            depth[q] = min(valuation(g ** i - 1, q), valuation(h ** j - 1, q))
    total = Fraction(0)
    for b in range(order):
        for d in range(order):
            weight = Fraction(1)
            for q, e in primes:
                f = min(e, depth[q] + valuation(order, q))
                modulus = q ** f
                offset = v * pow(h, d, modulus)
                if q != 3:
                    offset += u * pow(g, b, modulus)
                weight *= normalized_norm(n - offset, q, f)
            total += weight
    return total / (order * order)


def compare(primes, u, v, g=9, h=25):
    modulus = 1
    for q, e in primes:
        modulus *= q ** e
    observed = direct(modulus, u, v, g, h)
    for n, weight in enumerate(observed):
        want = predicted(n, u, v, primes, g, h)
        if weight != want:
            raise ValueError((modulus, n, u, v, g, h, weight, want))
    if sum(observed) != modulus:
        raise ValueError("target mean differs from 1")
    return observed


def main():
    comparisons = 0
    for q, max_e in [(3, 5), (7, 3), (11, 2), (19, 2)]:
        for e in range(1, max_e + 1):
            for u, v in [(1, 1), (1, 4), (4, 1)]:
                comparisons += len(compare([(q, e)], u, v))
    print(f"Single-prime actual-base checks cover {comparisons} target/family/precision entries.")
    joint = compare([(3, 2), (7, 1)], 1, 1)
    marginal = direct(9, 1, 1)[31 % 9] * direct(7, 1, 1)[31 % 7]
    if (joint[31], marginal) != (Fraction(17, 63), Fraction(58, 189)):
        raise ValueError("coupled example mismatch")
    print(f"Modulus 63, n=31: coupled {joint[31]}, marginal product {marginal}.")
    # Force depth 2 to exercise the formula at an exceptional lifting depth.
    # This synthetic check makes no assertion about Wieferich primes for 9 and 25.
    for e in [1, 2, 3]:
        compare([(7, e)], 1, 4, 9 ** 7, 25 ** 7)
    print("Synthetic depth-2 test passed through modulus 343.")


if __name__ == "__main__":
    main()
