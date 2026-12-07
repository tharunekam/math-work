"""Exact checks of complement, binary-tail and short factorial-interval estimates."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial
import json


def complement(order, marks):
    row = [F(1)]
    for e in marks:
        y = F(1, 1 << e)
        row.append(F(0))
        for i in range(len(row) - 1, 0, -1):
            row[i] += y * row[i - 1]
    den, total = 1, F(1)
    for i in range(1, len(row)):
        den *= order - i + 1
        total += row[i] / den
    return total


def moment(d, marks):
    row = [1]
    for e in marks:
        row.append(0)
        for k in range(len(row) - 1, 0, -1):
            row[k] += (1 << e) * row[k - 1]
    return sum(c * factorial(d + i - 1) // factorial(d - 1) for i,c in enumerate(row))


def greedy(value):
    marks = []
    while (gap := value - moment(1, marks)) > 0:
        e = (gap & -gap).bit_length() - 1
        assert not marks or e > marks[-1]
        marks.append(e)
    return marks if gap == 0 else None


def verify():
    counters = dict(exceptional_prefix_separations=0, large_order_tail_bounds=0,
                    short_factorial_steps=0, finite_order_slope_gaps=0,
                    normalized_slope_bounds=0, exact_greedy_targets=0)
    actual = []
    for n in range(1, 8):
        m = 32*(n+2)*(1 << n)+1
        p = n+2
        for b in range(min(n,4)):
            base = tuple(range(1,b+1))
            for f in (n+5,n+6,n+11):
                x = F(1,1 << f)
                for spacing in (1,2,3):
                    u = (f,)+tuple(f+spacing+i+1 for i in range(n-b-1))
                    v = tuple(f+i for i in range(1,n-b+1))
                    at, bt = complement(p, base+u), complement(p, base+v)
                    assert at/bt-1 >= x / (4*p*(1 << n))
                    counters['exceptional_prefix_separations'] += 1
                    s, t = complement(m, base+u), complement(m,base+v)
                    assert abs(s/t-1) <= 8*x/m
                    assert at/bt-1 > 8*x/m
                    counters['large_order_tail_bounds'] += 1
    for h in range(4,41):
        for ell in range(1,(h+1)//2):
            assert F(2,h)*(1+F(2,h*(h-2))) < F(1,ell)
            counters['finite_order_slope_gaps'] += 1
        for b in range(1,min(6,h)):
            for marks in combinations(range(1,8),b):
                ah, prev = complement(h,marks), complement(h-1,marks)
                assert ah <= prev <= ah * (1+F(2,h*(h-2)))
                counters['normalized_slope_bounds'] += 1
    for m in range(20,95):
        for d in range(1,13):
            prod = factorial(m+d)//factorial(m)
            nxt = factorial(m+1+d)//factorial(m+1)
            assert F(nxt,prod) == 1+F(d,m+1)
            counters['short_factorial_steps'] += 1
    for n in range(1,7):
        for t in combinations(range(1,15),n):
            value = moment(3,t)
            ordinary = greedy(value)
            if ordinary is not None:
                assert moment(1,ordinary) == value
                actual.append([list(t),ordinary])
            counters['exact_greedy_targets'] += 1
    return dict(**counters, successful_nonempty_exceptional_sets_in_fixture=actual)


if __name__ == '__main__':
    print(json.dumps(verify(), sort_keys=True, indent=2))
