"""Exact finite digit re-encoding and entropy upper-bound checks."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm, prod
import json


def is_b3(A):
    sums = [sum(t) for t in combinations_with_replacement(A,3)]
    return len(sums) == len(set(sums))


def pack_if_selected(a,digits):
    code, place = 0, 1
    for q,u,addresses in digits:
        r = a%q
        if r not in addresses:
            return None
        code += place*addresses[r]
        place *= u
        a //= q
    return code + place*a


def entropy_cubed_bound(digits,t,card):
    d = [len(addresses) for _,_,addresses in digits]
    exponent = lcm(*(v*v for v in d)) if d else 1
    rhs = Fraction(6*(3*t+1))**exponent
    for v in d:
        rhs *= Fraction(v**3,6)**exponent
        rhs *= 2**(3*exponent//v)
        rhs *= Fraction(3,4)**(exponent//(v*v))
    return card**(3*exponent) <= rhs


N = 18
base_codes = [(2,1,{0:0}),(3,4,{0:0,2:1}),(5,4,{2:1,4:0}),
              (5,13,{0:4,1:0,3:1}),(7,30,{0:19,2:1,5:5,6:0})]
boxes = [()] + [(v,) for v in base_codes] + list(product(base_codes,repeat=2))
boxes.extend([(base_codes[2],base_codes[1],base_codes[3]),
              (base_codes[4],base_codes[2],base_codes[1]),
              (base_codes[0],)*5])
sets = [A for k in range(5) for A in combinations(range(1,N+1),k) if is_b3(A)]
tested = 0
for box in boxes:
    Q = prod(q for q,_,_ in box)
    U = prod(u for _,u,_ in box)
    T = N//Q
    mapping = {a:pack_if_selected(a,box) for a in range(1,N+1)}
    assert len(set(v for v in mapping.values() if v is not None)) == sum(v is not None for v in mapping.values())
    for A in sets:
        out = [mapping[a] for a in A if mapping[a] is not None]
        assert min(out,default=0) >= 0 and max(out,default=0) < U*(T+1)
        assert is_b3(out)
        assert entropy_cubed_bound(box,T,len(out))
        tested += 1
print(json.dumps({"N":N,"distinct_digit_boxes":len(boxes),"distinct_B3_sets":len(sets),
                  "exact_reencodings_and_entropy_bounds":tested},sort_keys=True))
