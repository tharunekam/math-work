"""Independent finite-domain and unrestricted one-/two-factor checks."""

from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import isqrt, prod
from pathlib import Path

from residual_search import binary_exponent_bound, satisfies, search, terminal_bound


def from_tuple(n, d, ps):
    # Solving the defining equation directly gives (N*A-D*B)*t=N*A.
    left, right = n*prod(ps), d*prod(p+1 for p in ps)
    if left <= right:
        return None
    t, rem = divmod(left, left-right)
    return None if rem else t


def compare(actual, expected):
    rows = list(actual)
    assert len(rows) == len(set(rows))
    assert set(rows) == expected, (set(rows)-expected, expected-set(rows))


def finite_domains():
    cases = 0
    for distinct in (False, True):
        form = combinations if distinct else combinations_with_replacement
        for prime in (False, True):
            domain = (2, 3, 5, 7) if prime else tuple(range(1, 11))
            for n in range(1, 10):
                for d in range(1, 10):
                    found = set()
                    for m in range(5):
                        for ps in form(domain, m):
                            t = from_tuple(n, d, ps)
                            if t is not None:
                                assert satisfies(n, d, t, ps)
                                assert t <= terminal_bound(n, m)
                                if t > 2*n:
                                    assert m and min(ps)+1 < 2*n*m
                                found.add((t, ps))
                        opts = dict(allowed=range(1, 11), distinct=distinct, primes_only=prime)
                        compare(search(n, d, m, **opts), found)
                        for lo, hi in [(2, 12), (10, 5), (4, 63)]:
                            expected = {(t, ps) for t, ps in found if lo <= t <= hi
                                        and (t-1).bit_count() == 1}
                            compare(search(n, d, m, binary=True, min_t=lo, max_t=hi, **opts),
                                    expected)
                        cases += 4
    return cases


def two_factor_oracle(n, d, t):
    high, low = n*(t-1), d*t
    if high == low:
        return {()}
    gap = high-low
    if gap < 0:
        return set()
    sols = set()
    if low % gap == 0:
        sols.add((low//gap,))
    # (gap*p-low)*(gap*q-low) = low*high. Positive factors recover p<=q.
    for i in range(1, isqrt(low*high)+1):
        j, rem = divmod(low*high, i)
        if rem == 0 and (i+low) % gap == 0 and (j+low) % gap == 0:
            sols.add(((i+low)//gap, (j+low)//gap))
    return sols


def unrestricted():
    cases = 0
    for n in range(1, 10):
        for d in range(1, 10):
            expected = {(t, ps) for t in range(2, 121) for ps in two_factor_oracle(n, d, t)}
            compare(search(n, d, 2, max_t=120), expected)
            # For a single unknown factor there is exactly one possible p per t.
            # The closed-form limit for t is small enough to check every t.
            one = set()
            for t in range(2, 4*n*n+1):
                gap = n*(t-1)-d*t
                if gap == 0:
                    one.add((t, ()))
                elif gap > 0 and (d*t) % gap == 0:
                    one.add((t, (d*t//gap,)))
            compare(search(n, d, 1), one)
            cases += 2
    return cases


def weight_inequality():
    cases = 0
    for k in range(6):
        for ps in combinations_with_replacement(range(1, 9), k):
            a, b = prod(ps), prod(p+1 for p in ps)
            for lower in range((min(ps)+1 if ps else 10)+1):
                assert lower*b <= lower*a+k*b
                cases += 1
    return cases


def main():
    root = Path(__file__).resolve().parent
    receipt = {'finite_domain_searches': finite_domains(),
               'unrestricted_domain_comparisons': unrestricted(),
               'weight_inequality_checks': weight_inequality()}
    assert terminal_bound(1, 0) == 2 and binary_exponent_bound(1, 0) == 0
    assert terminal_bound(2, 2) == 2048 and binary_exponent_bound(2, 2) == 10
    assert satisfies(2, 1, 5, iter((3, 5)))
    assert not list(search(2, 1, 3, min_t=1, max_t=1))
    compare(search(2, 1, 1, allowed=[3, 3, 3]), {(2, ()), (3, (3,))})
    for n, d, m in [(0, 1, 0), (1, 0, 0), (1, 1, -1), (1.5, 1, 1)]:
        try:
            list(search(n, d, m))
        except ValueError:
            pass
        else:
            raise AssertionError("invalid integer domain accepted")
    sample = sorted(search(2, 1, 2, binary=True, primes_only=True, distinct=True))
    assert all(satisfies(2, 1, t, ps) for t, ps in sample)
    assert sample == [(2, ()), (3, (3,)), (5, (3, 5))]
    receipt['example'] = {'N': 2, 'D': 1, 'M': 2, 'binary': True,
                          'distinct_primes': True, 'solutions': sample}
    receipt['sha256'] = {name: sha256((root/name).read_bytes()).hexdigest()
                         for name in ('residual_search.py', 'verify_residual_search.py')}
    receipt['passed'] = True
    output = json.dumps(receipt, indent=2)+'\n'
    (root/'verification.json').write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
