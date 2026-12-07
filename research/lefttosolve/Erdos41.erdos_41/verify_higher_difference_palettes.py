"""Enumerate all h-sums in the guarded odd/even moment construction."""

from itertools import combinations, combinations_with_replacement
from math import factorial, isqrt

from verify_double_fibre_spectra import prime_after


def digits(y, powers, p, radix):
    return sum(pow(y, exponent, p) * radix**i for i, exponent in enumerate(powers))


def row(h, p, modulus):
    q = h // 2
    support = [v for v in range(1, p) if v % 2 and 2 * h * v < p]
    parameters = [y for v in support for y in (-v, v)]
    odd = list(range(1, 2*q, 2))
    even = list(range(2, 2*(h-q)+1, 2))
    base = h * p + 1
    lows = {y: digits(y, odd, p, base) for y in parameters}
    highs = {y: digits(y, even, p, base) for y in parameters}
    guard = prime_after(max(h*max(lows.values()), isqrt(modulus)+1))
    if modulus % guard == 0:
        guard = prime_after(guard)
    return [{y: guard*highs[y] + modulus*lows[y] for y in parameters},
            max(lows.values()), support]


def run():
    rows = totals = tracked = 0
    for h in (3, 4, 5, 6, 7):
        for p in (37, 59, 83):
            for modulus in (1, 2, 35, 1009, 2310):
                values, cutoff, support = row(h, p, modulus)
                sums = set()
                for terms in combinations_with_replacement(values.values(), h):
                    value = sum(terms)
                    assert value not in sums
                    sums.add(value)
                gaps = [abs(values[d]-values[-d]) for d in support]
                assert len(set(gaps)) == len(gaps)
                assert all(g % modulus == 0 and 0 < g // modulus <= cutoff for g in gaps)
                q = h // 2
                allowed = {abs(x-y) // modulus for x,y in combinations(values.values(), 2)
                           if (x-y) % modulus == 0 and 0 < abs(x-y) // modulus <= cutoff}
                assert len(allowed) ** q <= 4**q * factorial(q)**2 * (q*cutoff)
                rows += 1
                totals += len(sums)
                tracked += len(gaps)
    print(f"{rows} critical ordinary B_h rows for orders 3 through 7")
    print(f"{totals} exact h-term multiset sums, {tracked} target short opposite-sheet edges")


if __name__ == "__main__":
    run()
