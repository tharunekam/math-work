"""Exact finite checks for PROJECTED_LCMS.md and the finite congruence example."""

import json
from fractions import Fraction
from math import gcd, lcm, prod


def centered(k, val):
    return prod(val - k + 1 + 2 * j for j in range(k))


def product(k, start):
    return prod(range(start + 1, start + k + 1))


def block(k, start):
    return lcm(*range(start + 1, start + k + 1))


def exception_groups(k):
    coords = range(-2 * k + 2, 2 * k - 1)
    values = {x: centered(k, x) for x in coords}
    groups = {}
    for s in range(1 - k, k):
        for t in range(1 - k, k):
            x, y = s - t, -s - t
            if values[x] and values[y]:
                ratio = Fraction(values[y], values[x])
                if ratio > 1:
                    groups.setdefault(ratio, set()).add((x, y))
    return groups


def check_spacing():
    counts = {'lengths': 0, 'coefficient_groups': 0, 'signed_crossings': 0}
    for k in range(2, 71):
        counts['lengths'] += 1
        for ratio, pairs in exception_groups(k).items():
            signed = {x for x, y in pairs}
            unsigned = sorted({abs(x) for x in signed})
            assert ratio.numerator % 2 and ratio.denominator % 2
            assert all(abs(y) > abs(x) for x, y in pairs)
            assert all(b - a >= 4 for a, b in zip(unsigned, unsigned[1:]))
            assert len(signed) <= (k + 1) // 2
            counts['coefficient_groups'] += 1
            counts['signed_crossings'] += len(pairs)
    permissible5 = [Fraction(b, a) for b in range(2, 13) for a in range(1,b)
                    if gcd(a, b) == 1 and 12 % (a * b) == 0]
    assert len(permissible5) == 7
    assert not (set(permissible5) & exception_groups(5).keys())
    counts['k5_no_exception_ratios'] = sorted(map(str, permissible5))
    example = exception_groups(11)[Fraction(15, 7)]
    assert 2520 % (15 * 7) == 0
    counts['k11_eligible_exception_15_over_7'] = sorted(example)
    return counts


def check_exact(k, n, m):
    p0, p1 = product(k, n), product(k, m)
    a, b = p0 // gcd(p0, p1), p1 // gcd(p0, p1)
    shifts = range(1 - k, k)
    values = {x: centered(k, x) for x in range(-2*k + 2, 2*k - 1)}
    ordinary = gcd(block(k, n), block(k, m))
    diff, total = m - n, m + n + k + 1
    ld = lcm(*(diff + s for s in shifts))
    lh = lcm(*(total + t for t in shifts))
    common = gcd(ld, lh)
    assert common % ordinary == 0
    bound = 2 * ordinary
    nonzero = 1
    exceptional = set()
    for s in shifts:
        for t in shifts:
            x, y = s - t, -s - t
            divisor = gcd(diff + s, total + t)
            residue = a * values[y] - b * values[x]
            assert residue % divisor == 0
            if residue:
                nonzero = lcm(nonzero, abs(residue))
            elif values[x] == 0:
                i, j = (k + 1 - x) // 2, (k + 1 - y) // 2
                assert 1 <= i <= k and 1 <= j <= k
                assert 2 * gcd(n + i, m + j) % divisor == 0
            else:
                exceptional.add(x)
    bound = lcm(bound, nonzero, *(2*n + k + 1 - x for x in exceptional))
    assert bound % common == 0
    if not exceptional:
        assert (2 * nonzero) % (common // ordinary) == 0
    sig = (-1)**k
    for offset in (-1, 1):
        forward = range(1, k) if offset == 1 else range(2, k+1)
        backward = range(2, k+1) if offset == 1 else range(1, k)
        raw_d = diff + offset
        raw_h = total + offset
        rd = raw_d // gcd(raw_d, prod(n+i for i in forward))
        rh = raw_h // gcd(raw_h, prod(n+i for i in backward))
        jd = (b-a)*n + (b*k if offset == 1 else b-a-a*k)
        jh = (sig*a-b)*n + (sig*a*(k+1)-b if offset == 1 else -b*k)
        assert jd % rd == 0 and jh % rh == 0
        for align in shifts:
            det_d = offset*(a+b)*k - (b-a)*align
            det_h = (sig*a-b)*align + offset*(sig*a+b)*k
            assert 0 < abs(det_d) < 2*b*k
            assert det_d % gcd(rd, total+align) == 0
            assert det_h % gcd(rh, diff+align) == 0
            if det_h == 0:
                assert (a+b)*(diff+align) % rh == 0
    return (2*k - 1)**2


def combine(residue, modulus, target, new_modulus):
    multiplier = (target - residue) * pow(modulus, -1, new_modulus) % new_modulus
    return residue + multiplier * modulus


def fifth_root(value):
    lo, hi = 0, 1 << ((value.bit_length() + 4) // 5)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**5 <= value:
            lo = mid
        else:
            hi = mid
    return lo


def crt_example():
    k = 5
    primes = [p for p in range(101, 260) if all(p % d for d in range(2, 17))]
    assert len(primes) >= k*k
    sites = [(p, -i, -j) for (i, j), p in zip(
        [(i,j) for i in range(1,6) for j in range(1,6)], primes)]
    sites.append((307, -6, -7))
    q = 311**3
    sites.append((311, -12 * pow(7, -1, q), -37 * pow(7, -1, q)))
    n, m, modulus = 0, 1, 8*9*25
    for p, u, v in sites:
        q = p**3
        assert (product(k, v) - 6*product(k, u)) % q == 0
        n = combine(n, modulus, u, q)
        m = combine(m, modulus, v, q)
        modulus *= q
    n += modulus**2
    target = fifth_root(6 * n**5)
    m += ((target - m + modulus//2) // modulus) * modulus
    assert abs(m-target) <= modulus//2 and n+k <= m
    assert (product(k, m) - 6*product(k, n)) % modulus == 0
    for (i,j), p in zip([(i,j) for i in range(1,6) for j in range(1,6)], primes):
        assert gcd(n+i,m+j) % p**3 == 0
    earlier, later = block(k,n), block(k,m)
    assert product(k,m) // later == 6 * (product(k,n) // earlier)
    diff, total = m-n, m+n+6
    ld = lcm(*range(diff-4,diff+5))
    lh = lcm(*range(total-4,total+5))
    assert ld % 307**3 == 0 and lh % 307
    assert lh % 311**3 == 0 and ld % 311
    assert earlier != later and product(k,m) != 6*product(k,n)
    return {'k':k,'n':str(n),'m':str(m),'modulus':str(modulus),
            'grid_primes':primes[:25],'exclusive_projected_primes':[307,311],
            'exact_defect_ratio':'6','log2_common_modulus_floor':modulus.bit_length()-1,
            'true_equal_lcms':False}


def resonances():
    tested = hits = 0
    for k in range(3, 30):
        sig = (-1)**k
        for b in range(2, 24):
            for a in range(1, b):
                if gcd(a,b) != 1:
                    continue
                for t in (-1, 1):
                    sels = [s for s in range(1-k,k) if (sig*a-b)*s + t*(sig*a+b)*k == 0]
                    active = (k % 2 == 1 and 2*k % (a+b) == 0)
                    assert bool(sels) == active
                    if active:
                        assert sels == [t*k*(b-a)//(a+b)]
                        s = sels[0]
                        for n in (-19,0,11):
                            jh = (sig*a-b)*n + (sig*a*(k+1)-b if t == 1 else -b*k)
                            assert 2*jh == (sig*a-b)*(2*n+k+1+t-s)
                        hits += 1
                    tested += 1
    return {'coefficient_length_signs': tested, 'resonant_signs': hits}


def main():
    comparisons = starts = 0
    for k in range(2, 12):
        for n in range(13):
            for m in range(n+k, n+k+11):
                comparisons += check_exact(k,n,m)
                starts += 1
    result = {'crossing_checks':comparisons,'disjoint_original_pairs':starts,
              'spacing':check_spacing(),'reflected_resonances':resonances(),
              'finite_model':crt_example()}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
