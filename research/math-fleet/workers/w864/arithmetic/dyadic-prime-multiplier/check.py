"""Certify small multipliers and every fourth-power successor dividing 3^256-1."""
import itertools
import json
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path


def trial_factors(n):
    result = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result.append(n)
    return result


def verify_prime(n, certificates, proven):
    if n in proven:
        return
    cert = certificates[str(n)]
    if cert.get('trial'):
        assert trial_factors(n) == [n]
    else:
        parts = cert['pocklington']
        primes = set()
        F = 1
        for prime, exponent, base in parts:
            q, e, a = int(prime), int(exponent), int(base)
            assert 1 < q < n and e > 0 and q not in primes
            primes.add(q)
            verify_prime(q, certificates, proven)
            F *= q ** e
            assert pow(a, n-1, n) == 1 and gcd(pow(a, (n-1)//q, n)-1, n) == 1
        assert (n-1) % F == 0 and F * F > n
    proven.add(n)


def classify_divisors(data):
    factors = Counter(map(int, data['factors']))
    assert prod(p**a for p, a in factors.items()) == 3**256-1
    proven = set()
    for p in factors:
        verify_prime(p, data['certificates'], proven)
    # Odd primes dividing k^4+1 all see k of order eight. Its 2-part is 1 or 2.
    eligible = sorted((p, a) for p, a in factors.items() if p % 8 == 1)
    assert len(eligible) == 11 and all(a == 1 for _, a in eligible)
    hits = []
    count = 0
    for powers in itertools.product(*(range(a+1) for _, a in eligible)):
        oddpart = prod(p**e for (p, _), e in zip(eligible, powers))
        for two in (1, 2):
            n = oddpart * two
            count += 1
            k = isqrt(isqrt(n-1))
            if k and k**4+1 == n:
                hits.append({'k': str(k), 'N': str(n), 'three_to_k4_mod_N': str(pow(3,k**4,n))})
    return len(proven), count, sorted(hits, key=lambda r:int(r['k']))


def exceptions():
    rows = []
    for u in [1,2,4,8]:
        for ell in [3,5,7,11,13]:
            if ell**3 > u**4:
                continue
            n = (u*ell)**4+1
            factors = trial_factors(n)
            phi = prod(p**(a-1)*(p-1) for p, a in Counter(factors).items())
            assert prod(factors) == n and (len(factors) == 1 or phi % ell != 0)
            rows.append({'u':u, 'ell':ell, 'N':n, 'prime_factors':factors, 'phi':phi})
    # 16^3 = 8^4, so there are no more odd primes to check.
    assert 17**3 > 8**4 and 16**3 == 8**4
    return rows


if __name__ == '__main__':
    source = Path(__file__).resolve().parents[1]/'four-ell-prime-data.json'
    proven, count, hits = classify_divisors(json.loads(source.read_text()))
    assert count == 4096
    passes = [int(row['k']) for row in hits if row['three_to_k4_mod_N'] == '1']
    assert all(len(trial_factors(k**4+1))==1 for k in passes)
    print(json.dumps({'certified_primes_including_dependencies':proven, 'divisors_checked':count,
                      'fourth_power_successors':hits, 'fermat_passes_all_prime':passes,
                      'threshold_exceptions':exceptions(), 'original_root_verdict':None},indent=2))
