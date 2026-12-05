"""Whole-period controls for the finite results used in UPPER_SIEVE_FIBRES.md."""
from itertools import combinations
from math import factorial, gcd, prod


def row_capacity(sites, prime, weights):
    histogram = [0] * prime
    for site in sites:
        histogram[site % prime] += weights[site]
    return max(histogram)


def check_windows(primes):
    period = prod(primes)
    x = primes[-1]
    max_h = 23
    direct = {}
    for h in range(1, max_h + 1):
        weights = [min(i + 1, h - i) for i in range(h)]
        direct[h] = [
            (len(sites), sum(weights[i] for i in sites))
            for b in range(period)
            for sites in [[i for i in range(h) if gcd(b + i + 1, period) == 1]]
        ]
    profiles = witnesses = completions = 0
    for cut in range(1, len(primes)):
        frozen = prod(primes[:cut])
        tail = primes[cut:]
        fibres = {b: range(b, period, frozen) for b in range(frozen)}
        total_empty = {
            h: [sum(direct[h][b][0] == 0 for b in fibres[a]) for a in range(frozen)]
            for h in direct
        }
        for h in direct:
            weights = [min(i + 1, h - i) for i in range(h)]
            for a in range(frozen):
                sites = [i for i in range(h) if gcd(a + i + 1, frozen) == 1]
                B = sum(row_capacity(sites, p, [1] * h) for p in tail)
                B_weighted = sum(row_capacity(sites, p, weights) for p in tail)
                full = [direct[h][b] for b in fibres[a]]
                for coord, baseline, bound in (
                    (0, len(sites), B),
                    (1, sum(weights[i] for i in sites), B_weighted),
                ):
                    vals = [pair[coord] for pair in full]
                    assert baseline - bound <= min(vals) <= max(vals) <= baseline
                    assert max(vals) - min(vals) <= bound
                profiles += 1
                if total_empty[h][a] == 0:
                    continue
                witnesses += 1
                for short in range(1, h + 1):
                    counts = [sum(s <= i < s + short for i in sites)
                              for s in range(h - short + 1)]
                    m = min(counts)
                    assert m * (h - short + 1) <= short * len(sites) <= short * B
                    if m <= len(tail):
                        substart = (a + counts.index(m)) % frozen
                        actual = total_empty[short][substart]
                        assert actual * (short + x)**m >= prod(tail) * factorial(m)
                        completions += 1
    return profiles, witnesses, completions


def check_transform(primes):
    """Integer Ramanujan sums in place of floating-point roots of unity."""
    q = prod(primes)
    phi = prod(p - 1 for p in primes)
    divisors = [chosen for size in range(len(primes) + 1)
                for chosen in combinations(primes, size)]
    evaluations = 0
    terms = 0
    for L in (3, 5, 9, 17, 38, 65):
        D = L // L.bit_length()
        weights = [L - abs(t) for t in range(1 - L, L)]
        support = range(1, 2 * L)
        all_terms = []
        for factors in divisors:
            d = prod(factors)
            phi_d = prod(p - 1 for p in factors)
            coeff = (-1)**len(factors) * (phi // phi_d)
            ramanujan = [prod((p - 1 if n % p == 0 else -1) for p in factors)
                         for n in range(d)]
            table = [coeff * sum(w * ramanujan[(b + i) % d]
                                 for i, w in zip(support, weights))
                     for b in range(d)]
            if d > 1:
                t = L % d
                assert all(abs(value) * phi_d <= phi * t * (d - t)
                           for value in table)
                terms += d
            all_terms.append((d, table))
        for b in range(q):
            # Multiplying the transform by L*phi keeps every term integral.
            total = sum(table[b % d] for d, table in all_terms)
            major = sum(table[b % d] for d, table in all_terms if 1 < d <= D)
            minor = sum(table[b % d] for d, table in all_terms if D < d)
            weight = sum(w for i, w in zip(support, weights) if gcd(b + i, q) == 1)
            assert total == q * weight
            assert minor == q * weight - phi * L * L - major
            assert 4 * abs(major) <= 3 * phi * D * D
            evaluations += 1
    return evaluations, terms


if __name__ == '__main__':
    for primes in ((2, 3, 5, 7), (2, 3, 5, 7, 11)):
        profiles, witnesses, completions = check_windows(primes)
        evaluations, terms = check_transform(primes)
        print(f'Q={prod(primes)}: {profiles} frozen profile/length pairs checked')
        print(f'  {witnesses} profiles with long empty witnesses, '
              f'{completions} eligible minimum-residual short-window checks')
        print(f'  {evaluations} exact full and minor Fourier identities, '
              f'{terms} exact individual divisor estimates')
