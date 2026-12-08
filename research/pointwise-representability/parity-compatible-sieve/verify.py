"""Finite tables and executable selection for all three primitive input residues."""
from collections import Counter
from math import prod

PRIMES = (7, 11, 19, 23, 31, 43, 47, 59)
COEFF = {1: (4, 4), 2: (4, 1), 3: (1, 1)}


def clears_three(r):
    return r % 3 != 0 or (r % 9 == 0 and r % 27 != 0)


def local_tables():
    caps = {}
    for p in PRIMES:
        order = next(k for k in range(1, p) if pow(9, k, p) == 1)
        cap = 0
        for alpha in (1, 4):
            for start in range(order):
                counts = Counter(alpha * pow(9, start+i, p) % p for i in range(42))
                cap = max(cap, max(counts.values()))
        caps[p] = cap
    assert tuple(caps.values()) == (14, 9, 5, 4, 3, 2, 2, 2)
    assert sum(caps.values()) == 41
    assert pow(25, 9, 27) == 1
    for beta in (1, 4):
        for n in range(27):
            ds = [d for d in range(9) if clears_three(n-beta*pow(25, d, 27))]
            assert len(ds) == (2 if n % 3 == 1 else 9)
    assert all((n-alpha-beta) % 4 == 1 for n, (alpha, beta) in COEFF.items())
    return caps


def check_grid(n, t):
    assert n % 4 and n > 8*9**(43*t+1)
    alpha, beta = COEFF[n % 4]
    expected_columns = 2 if n % 3 == 1 else 9
    seen = set()
    for block in range(t):
        b0 = t + 2 + 42*block
        for col in range(3*t):
            column_count = 0
            for d in range(9*col, 9*col+9):
                y = beta*25**d
                if not clears_three(n-y):
                    continue
                r = next(n-alpha*9**b-y for b in range(b0,b0+42)
                         if all((n-alpha*9**b-y) % p for p in PRIMES))
                assert r > 0 and r % 4 == 1 and clears_three(r)
                assert r not in seen
                seen.add(r)
                column_count += 1
            assert column_count == expected_columns
    assert len(seen) == 3*expected_columns*t*t
    return len(seen)


if __name__ == '__main__':
    caps = local_tables()
    print('42-row maxima:', caps, 'sum', sum(caps.values()))
    print('Modulo 27: 2 columns when n=1 mod 3, 9 otherwise; both coefficients verified.')
    tests = 0
    witnessed = 0
    for t in (1, 2, 3, 5):
        cutoff = 8*9**(43*t+1)
        for offset in range(1, 109):
            if (cutoff+offset) % 4:
                witnessed += check_grid(cutoff+offset, t)
                tests += 1
    print('End-to-end examples:', tests, 'distinct residuals per input summed:', witnessed)
