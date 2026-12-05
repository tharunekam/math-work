"""Count a rigorous upper superset of admissible terminal factorial orders."""
from array import array
from bisect import bisect_left, bisect_right
from math import factorial
import json, sys

BITS = 60
UNIT = 1 << BITS


def factorial_scales(limit):
    m = UNIT
    vals = array('Q', [m])
    for n in range(1, limit + 1):
        x = n * m
        m = x >> (x.bit_length() - BITS - 1)
        assert UNIT <= m < 2 * UNIT
        vals.append(m)
    return vals


def windows(m, n):
    for scale, divisor in ((1, 2), (1, 1), (2, 1)):
        a = m * scale * (n - 1)
        b = divisor * (n + 1)
        lower = max(UNIT, (a + b - 1) // b)
        upper = min(2 * UNIT - 1, m * scale * (n + 1) // (divisor * (n - 1)))
        if lower <= upper:
            yield lower, upper


def self_test():
    cap = 256
    vals = factorial_scales(cap)
    fac = [factorial(i) for i in range(cap + 1)]
    tested = 0
    for p in range(8, cap + 1):
        n = 1 << (p.bit_length() - 1)
        for q in range(p, cap + 1):
            top = fac[q].bit_length() - fac[p].bit_length()
            for d in range(max(0, top - 1), top + 2):
                a, b = fac[q], fac[p] << d
                if (p-1) * max(a,b) <= p * min(a,b):
                    assert any(lo <= vals[p] <= hi for lo, hi in windows(vals[q], n))
                    tested += 1
    return tested


def count(limit):
    assert 2 * limit * limit <= UNIT
    vals = factorial_scales(limit)
    per_q = array('I',[0]) * (limit+1)
    n = 1
    while n <= limit:
        top = min(2*n-1,limit)
        group = sorted(vals[n:top+1])
        if n <= 4:
            for q in range(n,limit+1):
                per_q[q] += min(q, top)-n+1
        else:
            for q in range(n,limit+1):
                total = sum(bisect_right(group,hi)-bisect_left(group,lo)
                            for lo,hi in windows(vals[q],n))
                # A group can overcount p>q only in q's own dyadic block.
                per_q[q] += min(total, min(q,top)-n+1)
        n *= 2
    return dict(limit=limit,precision=BITS,self_test_exact_hits=self_test(),
                all_pairs=limit*(limit+1)//2,upper=sum(per_q),
                largest_row_upper=max(per_q))


if __name__ == '__main__':
    print(json.dumps(count(int(sys.argv[1]) if len(sys.argv)>1 else 100000)))
