"""Exact finite diagnostics for FINITE_CRT_AND_AP_OBSTRUCTION.md.

These checks are not a proof or a Lean certificate. The formulas are evaluated
with independent integer factorial-valuation calculations, and small binomial
values are also evaluated directly.
"""

from math import comb, factorial, gcd, prod
import json


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def next_allowed_prime(lower, modulus, excluded=()):
    p = max(2, lower + 1)
    while not (is_prime(p) and gcd(p, modulus) == 1 and p not in excluded):
        p += 1
    return p


def vp(n, p):
    assert n > 0 and is_prime(p)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def factorial_valuation(n, p):
    out = 0
    while n:
        n //= p
        out += n
    return out


def central_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def window_valuation(n, width, p):
    assert n >= width >= 1
    return sum(vp(n - j, p) for j in range(width))


def totient(m):
    assert m >= 1
    return sum(gcd(i, m) == 1 for i in range(1, m + 1))


def merge_coprime(a, m, b, n):
    assert m >= 1 and n >= 1 and gcd(m, n) == 1
    if n == 1:
        return a % m, m
    t = ((b - a) * pow(m, -1, n)) % n
    return (a + m * t) % (m * n), m * n


def make_crt(width, alignment_modulus, alignment_residue, paid, avoided):
    assert width >= 1 and alignment_modulus >= 1
    primes = [p for p, _, _ in paid] + list(avoided)
    assert len(primes) == len(set(primes))
    assert all(is_prime(p) and p > width and gcd(p, alignment_modulus) == 1
               for p in primes)
    a, period = alignment_residue % alignment_modulus, alignment_modulus
    for p, e, j in paid:
        assert e >= 1 and 0 <= j < width
        a, period = merge_coprime(a, period, j - p**e, p**(2 * e))
    for p in avoided:
        a, period = merge_coprime(a, period, -1, p)
    return a, period


def check_prescriptions(n, width, modulus, residue, paid, avoided):
    assert n >= width
    assert (n - residue) % modulus == 0
    for p, e, j in paid:
        assert vp(n - j, p) == e
        assert window_valuation(n, width, p) == e
        assert central_valuation(n, p) >= e
    for p in avoided:
        assert window_valuation(n, width, p) == 0


counts = {}

# Independent cross-check of the valuation implementation on small binomials.
count = 0
for n in range(151):
    for p in (2, 3, 5, 7, 11, 13):
        assert central_valuation(n, p) == vp(comb(2 * n, n), p)
        count += 1
counts["direct_binomial_valuation_crosschecks"] = count

# The new uniform residue, including binary blocks and every possible low digit.
count = 0
for p in (2, 3, 5, 7, 11):
    for e in range(1, 5):
        power = p**e
        assert central_valuation(power - 1, p) == e
        for j in range(p):
            for t in range(6):
                n = (j - power) % (power * power) + t * power * power
                assert n > j
                assert vp(n - j, p) == e
                assert central_valuation(n, p) >= e
                count += 1
counts["uniform_payment_residue_cases"] = count

# Complete CRT classes: arbitrary alignment, empty sets, and assigned offsets.
count = 0
for width in range(1, 10):
    small_radical = prod(p for p in range(2, width + 1) if is_prime(p))
    selected = []
    p = width
    for _ in range(3):
        p = next_allowed_prime(p, small_radical)
        selected.append(p)
    for modulus in sorted({1, small_radical, small_radical**2}):
        for residue in (0, 1, modulus - 1, 2 * modulus + 3):
            for paid, avoided in (
                ([], []),
                ([], selected),
                ([(selected[0], 1, 0)], []),
                ([(selected[0], 1 + width % 3, 0),
                  (selected[1], 2, width - 1)], [selected[2]]),
            ):
                a, period = make_crt(width, modulus, residue, paid, avoided)
                expected = modulus * prod(p**(2 * e) for p, e, _ in paid) * prod(avoided)
                assert period == expected and 0 <= a < period
                for t in range(1, 7):
                    n = a + (width + t) * period
                    check_prescriptions(n, width, modulus, residue, paid, avoided)
                    count += 1
counts["finite_crt_progression_members"] = count

# Constructive AP obstruction with a fresh prime >max(2r,width).
count = 0
samples = []
for modulus in range(1, 13):
    exponent = totient(modulus)
    assert exponent >= 1
    for residue in (0, 1, modulus, 2 * modulus + 1):
        r = residue if residue else modulus
        for width in (1, 2, 5):
            excluded = (2, 3, 5)
            p = next_allowed_prime(max(2 * r, width), modulus, excluded)
            assert (pow(p, exponent, modulus) - 1) % modulus == 0
            previous = r
            for k in range(1, 5):
                n = r * p**(exponent * k)
                assert n > previous and n > width and n >= residue
                assert (n - residue) % modulus == 0
                assert central_valuation(n, p) == 0
                assert window_valuation(n, width, p) == exponent * k
                previous = n
                count += 1
            if modulus in (1, 4, 6) and residue == 0 and width == 2:
                samples.append({"modulus": modulus, "residue": residue,
                                "width": width, "r": r, "p": p,
                                "exponent_step": exponent,
                                "first_bad_endpoint": r * p**exponent})
counts["fresh_prime_geometric_obstructions"] = count

# The efficient version must also handle p=2, p|r, and p<=window width.
count = 0
for modulus in range(1, 12):
    for p in (2, 3, 5, 7):
        if gcd(p, modulus) != 1:
            continue
        for residue in (0, p, p * p, modulus + 1):
            r = residue if residue else modulus
            exponent = totient(modulus)
            base = central_valuation(r, p)
            for k in range(base + 1, base + 4):
                n = r * p**(exponent * k)
                width = min(5, n)
                assert (n - residue) % modulus == 0
                assert central_valuation(n, p) == base
                assert vp(n, p) == vp(r, p) + exponent * k
                assert window_valuation(n, width, p) > base
                count += 1
counts["general_coprime_prime_obstructions"] = count

# Integrated finite-CRT prescriptions plus fresh unpaid primes, with small periods.
count = 0
for width, modulus, residue, paid, avoided in (
    (1, 1, 0, [(2, 1, 0)], []),
    (1, 1, 0, [(2, 1, 0)], [3]),
    (2, 2, -1, [(3, 1, 1)], [5]),
    (2, 2, -1, [(3, 1, 0)], []),
    (3, 6, -1, [(5, 1, 2)], []),
):
    a, period = make_crt(width, modulus, residue, paid, avoided)
    r = a if a else period
    p = next_allowed_prime(max(2 * r, width), period)
    exponent = totient(period)
    for k in range(1, 4):
        n = r * p**(exponent * k)
        check_prescriptions(n, width, modulus, residue, paid, avoided)
        assert (n - a) % period == 0
        assert central_valuation(n, p) == 0
        assert window_valuation(n, width, p) == exponent * k
        count += 1
counts["integrated_local_success_global_failure_cases"] = count

# Directly exercise finite Euclid selection, avoiding any prime-distribution input.
count = 0
for modulus, residue, width, excluded in (
    (1, 0, 1, ()), (2, 1, 2, (3,)), (3, 0, 2, (2, 5)), (4, 2, 3, ())
):
    r = residue if residue else modulus
    height = max(2 * r, width)
    c = modulus * factorial(height) * prod(excluded)
    candidate = c + 1
    p = 2
    while candidate % p:
        p += 1
    assert is_prime(p)
    assert p > height and p not in excluded and gcd(p, modulus) == 1
    count += 1
counts["finite_euclid_prime_selection_cases"] = count

print(json.dumps({"status": "PASS", "counts": counts, "samples": samples,
                  "scope": "Exact finite diagnostics only; no Lean check or catalog closure."},
                 indent=2, sort_keys=True))
