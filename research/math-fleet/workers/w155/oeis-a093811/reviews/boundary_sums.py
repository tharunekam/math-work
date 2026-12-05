"""Independently check the divisor partition and strict H2/H3 bounds at decimal endpoints."""
from collections import Counter
from functools import cache
from math import isqrt, prod
from random import Random
import json


@cache
def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def indices():
    cases = {
        0: {}, 1: {}, 99: {3: 2, 11: 1}, 100: {2: 2, 5: 2},
        10**7 - 1: {3: 2, 239: 1, 4649: 1}, 10**7: {2: 7, 5: 7},
        10**7 + 1: {11: 1, 909091: 1},
        10**17 - 1: {3: 2, 2071723: 1, 5363222357: 1}, 10**17: {2: 17, 5: 17},
        10**17 + 1: {11: 1, 103: 1, 4013: 1, 21993833369: 1},
        10**18 - 4: {2: 2, 3: 1, 43: 1, 691: 1, 983: 1, 3943: 1, 723589: 1},
        10**18 - 3: {47: 1, 1283: 1, 949261: 1, 17469877: 1},
        10**18 - 2: {2: 1, 223: 1, 208513: 1, 10753058401: 1},
        10**18 - 1: {3: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1, 52579: 1, 333667: 1},
        (10**9 - 1)*10**9: {2: 9, 3: 4, 5: 9, 37: 1, 333667: 1},
    }
    for j in (15, 16):
        cases[99*10**j] = {2:j, 3:2, 5:j, 11:1}
    rng = Random(93811)
    for _ in range(80):
        factors = Counter(rng.choice((2, 3, 5, 7, 11, 13, 17, 19, 23, 29)) for _ in range(rng.randrange(5, 25)))
        cases[prod(p**e for p,e in factors.items())] = factors
    return sorted(cases.items())


def divisors(factors):
    if not factors:
        yield 1
        return
    (p,e), *tail = factors
    for d in divisors(tail):
        for k in range(e+1):
            yield d * p**k


def weight(n):
    return prod(map(int, str(n))) if n else 1


def main():
    audit, boundary = Counter(), Counter()
    for n, factors in indices():
        assert not n or prod(p**e for p,e in factors.items()) == n
        assert all(prime(p) for p in factors)
        width = len(str(n))
        rem_cut = 10**(width-4) if width >= 8 else None
        total = all_cofactors = short = rem = tail = count = 0
        bands = Counter()
        for q in divisors(list(factors.items())) if n else ():
            count += 1
            q_weight = weight(n//q)
            total += weight(q)
            all_cofactors += q_weight
            if q in (99, 100, 10**9-1, 10**9):
                boundary[str(q)] += 1
            if q == rem_cut:
                boundary['remainder_lower_endpoint'] += 1
            if q >= 10**9:
                tail += q_weight
            if q < 100:
                short += q_weight
            elif rem_cut is not None and q >= rem_cut:
                rem += q_weight
            else:
                d = len(str(q))-1
                assert 10**d <= q < 10**(d+1)
                bands[d] += q_weight
        assert count == (prod(e+1 for e in factors.values()) if n else 0)
        assert all_cofactors == total
        k = max(18, width+1)
        assert n < 10**(k-1) and 3*total < 4*9**k
        audit['H2'] += 1
        audit['indices'] += 1
        audit['ordered_divisor_pairs'] += count
        if n < 10**7:
            assert total <= 10**7 * 9**7
            continue
        assert short <= 5*9**width and rem <= 100000*9**5
        for d in range(2, width-4):
            assert 2*9**d*bands[d] <= 13*5**d*9**width
            audit['cofactor_decades'] += 1
        assert short + sum(bands.values()) + rem == total
        if width >= 18 and n < 10**width - 2:
            assert tail == sum(w for d,w in bands.items() if d >= 9) + rem
            assert 1000*tail < 81*9**width
            audit['H3'] += 1
        elif width >= 18:
            audit['H3_excluded_upper_endpoints'] += 1
    assert all(boundary[k] for k in ('99','100','999999999','1000000000','remainder_lower_endpoint'))
    return {'sample_checks':dict(sorted(audit.items())), 'included_endpoints':dict(sorted(boundary.items()))}


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
