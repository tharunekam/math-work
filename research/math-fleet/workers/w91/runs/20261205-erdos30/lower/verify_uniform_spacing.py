"""Check the finite bridge from triangular gap counts to the linear spacing gain."""
import json
from math import isqrt

CAP = 10_000_000

def triangular(j):
    return j * (j + 1) // 2

def block_value(m):
    j = (isqrt(8 * m + 1) - 1) // 2
    assert triangular(j) <= m < triangular(j + 1)
    return j * (j + 1) * (2 * j + 1) // 6 + (j + 1) * (m - triangular(j))

def verify():
    q = 0
    index = 1
    next_break = triangular(1)
    worst_num, worst_den, worst_order = 2, 1, None
    first_basic_failure = None
    min_bridge_margin = None
    orders = 0
    bose_orders = 0
    bose_margin = None
    for m in range(1, CAP // 2 + 1):
        q += index
        if m == next_break:
            index += 1
            next_break = triangular(index)
        assert q == block_value(m)
        for r in (2*m, 2*m+1):
            if r > CAP:
                continue
            orders += 1
            if r >= 4:
                bose_orders += 1
                modulus = r*r-1
                # All positive residues up to m avoid the forbidden subgroup.
                assert m < r+1 and (2*modulus+r*(r-1)+2*r-1)//(2*r)-r >= m
                margin = 10000*q-modulus-5000*(r-1)
                assert margin > 0
                bose_margin = margin if bose_margin is None else min(bose_margin, margin)
                diameter_gap = (2*(modulus+q)+r*(r-1)+2*r-1)//(2*r)
                assert 10000*r*diameter_gap > 15001*modulus
            v, k = r*r+r+1, r+1
            exact = 10000*q-v-5000
            assert exact > 0
            if min_bridge_margin is None or exact < min_bridge_margin:
                min_bridge_margin = exact
            # Independently compare after rounding the original counting bound.
            h0 = v + r*k//2
            g = (h0+q+k-1)//k
            assert 10000*g*k > 15001*v
            if first_basic_failure is None and 10000*((h0+k-1)//k)*k <= 15001*v:
                first_basic_failure = r
            if g*k*worst_den < worst_num*v:
                worst_num, worst_den, worst_order = g*k, v, r
    # Enumerate every translated order-three Bose ruler independently.
    from itertools import combinations
    small_gaps = []
    for x, y in combinations(range(1, 8), 2):
        marks = (0, x, y)
        differences = [(a-b)%8 for a in marks for b in marks if a!=b]
        if sorted(differences)==[1,2,3,5,6,7]:
            small_gaps.append(max(x, y-x, 8-y))
    assert small_gaps and min(small_gaps) == 5
    return dict(orders_checked=orders, first_order=2, last_order=CAP,
                bose_analytic_orders_checked=bose_orders,
                bose_minimum_unrounded_integer_margin=bose_margin,
                bose_order_three_normalized_sets=len(small_gaps),
                bose_order_three_minimum_gap=min(small_gaps),
                minimum_unrounded_integer_margin=min_bridge_margin,
                smallest_rounded_ratio=dict(order=worst_order,numerator=worst_num,denominator=worst_den),
                first_failure_of_distinct_spacings_only=first_basic_failure)

if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
