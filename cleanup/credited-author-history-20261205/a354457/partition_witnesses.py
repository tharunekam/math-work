"""Recover and validate equal-cardinality, equal-product sides of supplied square witnesses."""
from functools import lru_cache
from math import prod


def balanced_split(numbers, n, target):
    assert len(numbers) == len(set(numbers)) == 2*n and min(numbers) >= 1
    assert prod(numbers) == target**2
    # Place the factors with the largest prime divisors first. Every state
    # must divide each side's remaining target, even when the other side is filled first.
    def largest_prime(k):
        p = 2
        best = 1
        while p*p <= k:
            while k % p == 0:
                best, k = p, k//p
            p += 1
        return max(best,k)
    items = sorted(numbers, key=lambda k:(largest_prime(k),k), reverse=True)
    suffix = [1] * (len(items) + 1)
    for i in range(len(items)-1,-1,-1):
        suffix[i] = items[i] * suffix[i+1]
    @lru_cache(maxsize=None)
    def visit(i, count, left):
        if count < 0 or len(items)-i < count: return None
        if i == len(items): return () if count == 0 and left == 1 else None
        value = items[i]
        if count and left % value == 0:
            used = visit(i+1, count-1, left//value)
            if used is not None: return (value,) + used
        if (suffix[i] // left) % value == 0:
            return visit(i+1, count, left)
        return None
    chosen = visit(0,n,target)
    if chosen is None: return None
    other = sorted(set(numbers)-set(chosen))
    assert len(chosen) == len(other) == n and prod(other) == prod(chosen) == target
    return sorted(chosen),other
