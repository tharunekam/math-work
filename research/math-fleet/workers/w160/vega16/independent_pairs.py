"""Exact sparse-half construction from two independent masks.

For each ordered pair of maximal independent sets I,J, saturate I, then
fill J minus I in increasing order of the mass of the neighbors in I.
There are no edges within either set. This therefore minimizes energy
among extensions on J with I saturated, including fractional ties.
All masses are nonnegative integers of even total. The resulting half
is specified by a single saturated mask and at most one pivot.
"""
from functools import cache
from model import ALL, NEIGHBORS, ORDER, audit, vertices


@cache
def maximal_sets():
    return tuple(audit()["maximal_independent_masks"])


def pair_half(weights):
    if len(weights) != ORDER or any(type(x) is not int or x < 0 for x in weights):
        raise ValueError("expected 16 nonnegative integer weights")
    total = sum(weights)
    if total <= 0 or total % 2:
        raise ValueError("expected positive even total weight")
    half = total // 2
    def mass(mask):
        return sum(weights[i] for i in vertices(mask))
    best = None
    for left in maximal_sets():
        ordered = sorted((mass(NEIGHBORS[i] & left), i) for i in vertices(ALL ^ left))
        needed = half - mass(left)
        if needed <= 0:
            mask = 0
            rest = half
            for v in vertices(left):
                if rest <= weights[v]:
                    return (0, mask, v, rest)
                rest -= weights[v]
                mask |= 1 << v
            raise AssertionError("independent set did not contain enough mass")
        for right in maximal_sets():
            rest, score, mask = needed, 0, left
            for cost, v in ordered:
                if not (right & (1 << v)):
                    continue
                taken = min(rest, weights[v])
                score += 2 * cost * taken
                if rest <= weights[v]:
                    sol = (score, mask, v, taken)
                    if best is None or sol < best:
                        best = sol
                    break
                rest -= taken
                mask |= 1 << v
    return best
