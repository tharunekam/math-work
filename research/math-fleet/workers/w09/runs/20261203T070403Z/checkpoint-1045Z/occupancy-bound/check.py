"""Exact rational constants, and exhaustive multinomial orbit counts at small sizes."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial, prod
import json
import sys


def exp_bounds(x, degree):
    lower = sum(x**k / factorial(k) for k in range(degree + 1))
    tail = x**(degree + 1) / factorial(degree + 1) / (1 - x / (degree + 2))
    return lower, lower + tail


def check_constants():
    exp2_lo, exp2_hi = exp_bounds(Q(2), 12)
    assert Q('7.38') < exp2_lo and exp2_hi < Q('7.39')
    assert exp_bounds(Q('2.1'), 6)[0] > 8
    m = 2500
    p_lo, p_hi = Q('.1352'), Q('.136')
    assert (1-Q(2, m-1)) / exp2_hi > p_lo and 1/exp2_lo < p_hi
    assert p_hi*2*Q(m,m-1) < Q('.273')
    assert p_hi*2*Q(m,m-1)**2 < Q('.274')
    assert 2-Q(5,m-1) > Q('1.997')
    assert p_lo*Q('1.997')**8 / factorial(8) > Q('.00084')
    assert m*Q('.00084') == Q('2.1')
    mean = [p_lo, 4*p_lo, 9*p_lo]
    variance = list(map(Q, ['.118', '.53', '1.12']))
    assert p_hi*(1-p_hi) < variance[0]
    assert 4*p_hi+Q('.273')-mean[1]**2 < variance[1]
    assert 9*p_hi+4*Q('.273')+Q('.274')-mean[2]**2 < variance[2]
    margins = list(map(Q, ['.0099', '.04', '.09']))
    for j in range(1, 4):
        baseline = Q(j*j,8) + (Q(j*j,8)+Q(j,2)+Q(1,2*(m+1))) / m
        assert mean[j-1] - baseline > margins[j-1]
    failures = [v/(v + m*delta**2) for v,delta in zip(variance, margins)]
    assert sum(failures) + Q(1,8) < Q(5,8)
    assert 1/exp2_hi > Q(2,15) and Q(3,8)*Q(2,15) == Q(1,20)
    return [str(f) for f in failures]


def partitions(remaining, max_entry, slots):
    if remaining == 0:
        yield ()
    elif slots and remaining <= max_entry*slots:
        for largest in range(min(remaining, max_entry), (remaining-1)//slots, -1):
            for tail in partitions(remaining-largest, largest, slots-1):
                yield (largest,) + tail


def finite(n):
    m, r = n-1, 2*(n-1)
    thresholds = [max(j*h*n - 2*h*(h-1) for h in range(1,m))
                  for j in (1,2,3)]
    total = favorable = 0
    for partition in partitions(r, r, m):
        boxes = tuple(reversed(partition + (0,)*(m-len(partition))))
        low = 0
        direct = True
        for h, box in enumerate(boxes[:-1],1):
            low += box
            direct = direct and n*low <= 2*h*(h-1)
        deficits = [sum(max(j-box,0) for box in boxes) for j in (1,2,3)]
        inferred = (n*boxes[-1] >= 8*n-12 and
                    all(n*v >= w for v,w in zip(deficits,thresholds)))
        assert inferred == direct
        orbit = factorial(m)//prod(factorial(c) for c in Counter(boxes).values())
        assignments = factorial(r)//prod(factorial(v) for v in boxes)
        weight = orbit*assignments
        total += weight
        if direct:
            favorable += weight
    assert total == m**r
    return dict(n=n, favorable=favorable, total=total,
                probability_decimal=round(favorable/total,8))


if __name__ == '__main__':
    print(json.dumps({'cantelli_bounds_at_m_2500': check_constants()}))
    for n in range(4, int(sys.argv[1]) + 1):
        print(json.dumps(finite(n)))
