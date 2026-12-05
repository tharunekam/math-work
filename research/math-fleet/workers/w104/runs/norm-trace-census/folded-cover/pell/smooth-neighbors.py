"""Find all k>1 with k-1 and k+1 supported on the supplied primes."""
import argparse
import itertools
import json
from math import isqrt, prod


def smooth(n, primes):
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def fundamental(d):
    root = isqrt(d)
    offset, denominator, quotient = 0, 1, root
    old_x, x = 0, 1
    old_y, y = 1, 0
    while True:
        old_x, x = x, quotient*x + old_x
        old_y, y = y, quotient*y + old_y
        if x*x - d*y*y == 1:
            return x, y
        offset = denominator*quotient - offset
        denominator = (d - offset*offset) // denominator
        quotient = (root + offset) // denominator


def all_indices(primes):
    rows = []
    numbers = []
    for size in range(1, len(primes)+1):
        for subset in itertools.combinations(primes, size):
            d = prod(subset)
            a, b = fundamental(d)

            def power_pair(x, y):
                return a*x + d*b*y, b*x + a*y

            ranks = {}
            bound = 1
            for p in primes:
                x, y = a, b
                rank = 1
                while y % p:
                    x, y = power_pair(x, y)
                    rank += 1
                v = 0
                while y % p == 0:
                    y //= p
                    v += 1
                ranks[p] = [rank, v]
                bound *= p**v

            x, y = a, b
            n = 1
            while y <= bound*n:
                if smooth(y, primes):
                    assert smooth(x-1, primes) and smooth(x+1, primes)
                    numbers.append(x)
                x, y = power_pair(x, y)
                n += 1
            rows.append(dict(d=d, x1=a, y1=b, ranks=ranks, bound=bound,
                             first_excluded_index=n))
    numbers.sort()
    assert len(numbers) == len(set(numbers))
    # Independent direct search verifies all reported indices through the last.
    direct = [k for k in range(2, numbers[-1]+1)
              if smooth(k-1, primes) and smooth(k+1, primes)]
    assert direct == numbers
    return dict(primes=primes, indices=numbers, divisible_by_221=[
        k for k in numbers if k % 221 == 0], radicands=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", nargs="+", type=int)
    args = parser.parse_args()
    print(json.dumps(all_indices(sorted(set(args.primes))), indent=2))
