"""Binary-polynomial certificate oracle for the normalized monomial derivative."""
from collections import Counter, defaultdict
from functools import cache
from math import gcd, lcm
import json
from pathlib import Path


def remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def polynomial_gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def multiply(a, b, p):
    c = 0
    m = p.bit_length() - 1
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a >> m:
            a ^= p
        b >>= 1
    return c


def power(a, d, p):
    z = 1
    while d:
        if d & 1:
            z = multiply(z, a, p)
        a = multiply(a, a, p)
        d >>= 1
    return z


@cache
def irreducibles(s):
    result = []
    for p in range(1 << s, 2 << s):
        root = remainder(2, p)
        f = root
        for k in range(1, s + 1):
            f = multiply(f, f, p)
            if k <= s // 2 and polynomial_gcd(f ^ root, p) != 1:
                break
        else:
            if f == root:
                result.append(p)
    return result


def trace_root(p):
    return (p >> (p.bit_length() - 2)) & 1


def lift_degree(p):
    return (p.bit_length() - 1) * (1 + trace_root(p))


@cache
def trace_parameters(n):
    return tuple(p for s in range(1, n + 1) if n % s == 0
                 for p in irreducibles(s) if n % lift_degree(p) == 0)


@cache
def minimal(u, p):
    conjugates = [u]
    w = multiply(u, u, p)
    while w != u:
        conjugates.append(w)
        w = multiply(w, w, p)
    coefficients = [1]
    for v in conjugates:
        new = [0] * (len(coefficients) + 1)
        for i, c in enumerate(coefficients):
            new[i] ^= multiply(c, v, p)
            new[i + 1] ^= c
        coefficients = new
    assert set(coefficients) <= {0, 1}
    return sum(c << i for i, c in enumerate(coefficients))


@cache
def projected(p, d):
    """Coefficient of X in X^d modulo X²+X+Y over F2[Y]/p."""
    y = remainder(2, p)
    a, b = 1, 0
    for bit in bin(d)[2:]:
        b = multiply(b, b, p)
        a = multiply(a, a, p) ^ multiply(b, y, p)
        if bit == '1':
            a, b = multiply(b, y, p), a ^ b
    return minimal(b, p)


def buckets(n, d):
    by_image = defaultdict(list)
    for p in trace_parameters(n):
        h = projected(p, d)
        by_image[h].append(p)
    return by_image


def multiplicity(h, ps):
    return sum(p.bit_length() - 1 for p in ps) // (h.bit_length() - 1)


def multiplicity_spectrum(n, by_image):
    histogram = Counter()
    for h, ps in by_image.items():
        histogram[2 * multiplicity(h, ps)] += h.bit_length() - 1
    histogram[0] = (1 << n) - sum(histogram.values())
    return histogram


def brute_force(n, d):
    modulus = irreducibles(n)[0]
    table = [power(i, d, modulus) for i in range(1 << n)]
    counts = Counter(a ^ table[i ^ 1] for i, a in enumerate(table))
    histogram = Counter(counts.values())
    histogram[0] = (1 << n) - len(counts)
    return histogram


def select_certificate(n, d, by_image):
    from itertools import combinations
    best = None
    for h, ps in by_image.items():
        if h in (2, 3):
            continue
        degree = h.bit_length() - 1
        weights = [(p, (p.bit_length() - 1) // degree) for p in ps]
        for size in (1, 2, 3):
            for group in combinations(weights, size):
                if sum(w for _, w in group) < 3:
                    continue
                lift = lcm(*(lift_degree(p) for p, _ in group))
                period = lcm(*((1 << lift_degree(p)) - 1 for p, _ in group))
                key = lift, period, size, h, tuple(group)
                if best is None or key < best:
                    best = key
    if best is None:
        return None
    lift, period, _, h, group = best
    return dict(degree_divisor=lift, exponent_modulus=period,
                exponent_residue=d % period, output_minpoly=hex(h),
                parameters=[dict(poly=hex(p), weight=w) for p, w in group])


def main():
    from random import Random
    rng = Random(104)
    checked = {}
    for n in range(2, 13):
        ds = sorted(set([1, 3, 5, 7, 11, 13, (1 << n) - 2] +
                        [rng.randint(1, (1 << n) - 1) for _ in range(3)]))
        for d in ds:
            assert multiplicity_spectrum(n, buckets(n, d)) == brute_force(n, d)
        checked[n] = len(ds)
    print('full-spectrum matches', checked, flush=True)
    blind = [5,7,13,73,115,119,145,175,187,215,245,325,329,371,455,545,595,665,805,847]
    cases = []
    for d in blind:
        row = {'exponent': d}
        for n in (4, 6, 8, 10, 12, 14):
            if gcd(d, (1 << n) - 1) != 1:
                continue
            images = buckets(n, d)
            assert multiplicity(3, images[3]) == 2
            has_defect = any(multiplicity(h, ps) >= 3 for h, ps in images.items())
            if has_defect:
                witness = select_certificate(n, d, images)
                assert witness
                assert multiplicity_spectrum(n, images) == brute_force(n, d)
                row.update(witness)
                break
        cases.append(row)
    assert [row['exponent'] for row in cases if len(row) == 1] == [5]
    obj = dict(full_spectrum_comparisons=checked, previously_blind_exponents=cases)
    output = Path(__file__).with_name('orbit-certificates.json')
    output.write_text(json.dumps(obj, indent=2) + '\n')
    print(json.dumps(cases), flush=True)


if __name__ == '__main__':
    main()
