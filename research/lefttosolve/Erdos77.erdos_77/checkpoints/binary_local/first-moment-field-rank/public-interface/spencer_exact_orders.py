"""Exact dyadic-root inversion and independent neighboring tests for Spencer's condition."""
from math import comb, factorial
import json


def floor_root(x, r):
    a, b = 0, 1 << ((x.bit_length()+r-1)//r)
    while b-a>1:
        m = (a+b)//2
        if m**r <= x:
            a = m
        else:
            b = m
    return b if b**r <= x else a


q = 10**50
num, fact = 1, 1
for j in range(1,65):
    fact *= j
    num = j*num+1
center = (2*num*q+fact)//(2*fact)
# The complete tail beyond 64 is at most 1/(64*64!).
assert (center-1)*64*fact < 64*num*q
assert (64*num+1)*q < (center+1)*64*fact
rows = []
for k in [17,244,246,248,256,286,300]:
    r, E = k-2, comb(k, 2)
    cap = 2**E
    low_budget = (cap*q-2*(center+1))//(2*E*(center+1))
    high_budget = (cap*q-2*(center-1))//(2*E*(center-1))
    lo_root = floor_root(2**r*factorial(r)*low_budget,r)
    hi_root = floor_root(2**r*factorial(r)*high_budget,r)
    assert lo_root == hi_root
    u = lo_root
    first, last = (u+r-1)//2, (u+r)//2
    assert (r-1)**2+1 <= 2*(2*first+1-r)
    N = last if comb(last,r)<=low_budget else first
    assert (center+1)*2*(E*comb(N,r)+1) <= q*cap
    assert q*cap < (center-1)*2*(E*comb(N+1,r)+1)
    rows.append(dict(k=k,optimal_order=str(N),scaled_integer_root=str(u),
                     candidates=[str(first),str(last)]))
print(json.dumps(dict(exp_center=str(center),denominator=str(q),rows=rows),indent=2))
