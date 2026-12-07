"""Compute the integer boundaries for rank and edit certificates in Ramsey graphs.

Python 3, standard library. Every comparison uses integers and 27/10 < e < 11/4.
"""
from math import comb
import json


def passes(k, t, rank):
    power = 1 << t
    loss = t if rank else power // 2
    order = (k - 1) * power + loss + 1
    edges = comb(k, 2)
    load = 2 * (edges * comb(order, k - 2) + 1)
    rhs = 1 << edges
    if 11 * load <= 4 * rhs:
        return True
    if 10 * rhs <= 27 * load:
        return False
    raise ArithmeticError((k, t, order))


def last_passing(k, rank):
    # Monotonicity of the integer order and of its binomial count gives a prefix.
    lo, hi = -1, k // 2 + 1
    assert not passes(k, hi, rank)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if passes(k, mid, rank):
            lo = mid
        else:
            hi = mid
    return [k, lo, k // 2 - 1 - lo]


if __name__ == "__main__":
    print(json.dumps({name: [last_passing(k, name == "rank") for k in range(2, 248)]
                      for name in ("rank", "edits")}, separators=(",", ":")))
