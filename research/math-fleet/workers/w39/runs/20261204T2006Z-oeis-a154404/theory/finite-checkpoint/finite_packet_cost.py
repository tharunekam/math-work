"""Lower-bound the fresh-prime cost of per-Catalan-row covering at the first joint55 target."""

from collections import defaultdict
from functools import reduce
from math import gcd, isqrt, prod

from first_joint_wheel import profile


def cheapest_fresh_primes(count, modulus):
    primes = []
    x = 3
    while len(primes) < count:
        if modulus % x and all(x % d for d in range(3, isqrt(x)+1, 2)):
            primes.append(x)
        x += 2
    return primes


if __name__ == "__main__":
    report, fib, _, cells = profile()
    modulus = int(report["modulus"])
    rows = defaultdict(list)
    for i, j in cells:
        rows[j].append(fib[i])
    cannot_use_one = 0
    for values in rows.values():
        if len(values) <= 1:
            continue
        common = reduce(gcd, (v - values[0] for v in values[1:]))
        while (core := gcd(common, modulus)) > 1:
            common //= core
        cannot_use_one += common == 1
    needs = len(rows) + cannot_use_one
    fresh = cheapest_fresh_primes(needs, modulus)
    assert (len(rows), cannot_use_one, needs, fresh[-1]) == (469, 454, 923, 7549)
    print("All fresh sets disjoint. Surviving rows:", len(rows))
    print("Rows requiring at least two fresh primes:", cannot_use_one)
    print("Necessary new primes:", needs)
    print("One per row alone, fresh-product bits:", prod(fresh[:len(rows)]).bit_length())
    print("Difference-gcd lower bound, fresh-product bits:", prod(fresh).bit_length())
