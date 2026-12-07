#!/usr/bin/env python3
"""Exact divisor search at fixed odd-coordinate sum for three square pyramids."""
import argparse
import itertools
import math
import subprocess
from collections import Counter


def pyramidal(index):
    return index * (index + 1) * (2 * index + 1) // 6


def small_divisors(factors, limit):
    divisors = [1]
    for p, multiplicity in Counter(factors).items():
        old = divisors[:]
        power = 1
        for _ in range(multiplicity):
            power *= p
            divisors.extend(d * power for d in old if d * power <= limit)
    return divisors


def primes_below_2_64(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    shifts = 0
    while d % 2 == 0:
        shifts += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(shifts - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def recover(index, target, factors):
    total = 2 * index + 1
    product = pyramidal(index) - target
    if product == 0:
        return (index, 0, 0), 1
    magnitude = abs(product)
    bound = int(magnitude ** (1 / 3))
    while (bound + 1) ** 3 <= magnitude:
        bound += 1
    while bound ** 3 > magnitude:
        bound -= 1
    tested = 0
    for d in small_divisors(factors, bound):
        for u in (d, -d):
            tested += 1
            pair_sum = total - u
            delta = pair_sum * pair_sum - 4 * (product // u)
            if delta < 0 or delta % 16 not in (0, 1, 4, 9):
                continue
            root = math.isqrt(delta)
            if root * root != delta or (pair_sum + root) % 2:
                continue
            v = (pair_sum + root) // 2
            w = pair_sum - v
            answer = (index - u, index - v, index - w)
            assert sum(map(pyramidal, answer)) == target
            return answer, tested
    return None, tested


def ranges(start, stop, size):
    for first in range(start, stop, size):
        yield list(itertools.chain.from_iterable((j, -j-1) for j in range(first, min(first + size, stop))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('stop', type=int)
    parser.add_argument('--target', type=int, default=8782)
    parser.add_argument('--batch', type=int, default=256)
    args = parser.parse_args()
    assert 0 <= args.start < args.stop and args.batch > 0
    verified_factors = set()
    total_tests = total_planes = 0
    for batch in ranges(args.start, args.stop, args.batch):
        numbers = [abs(pyramidal(s) - args.target) for s in batch]
        assert max(numbers) < 2**64
        inp = ''.join(str(n) + '\n' for n in numbers)
        result = subprocess.run(['factor'], input=inp, text=True, capture_output=True, check=True)
        lines = result.stdout.splitlines()
        assert len(lines) == len(batch)
        for s, n, line in zip(batch, numbers, lines):
            value, text = line.split(':', 1)
            fs = list(map(int, text.split()))
            assert int(value) == n and (n == 0 or math.prod(fs) == n)
            for p in fs:
                if p not in verified_factors:
                    assert primes_below_2_64(p)
                    verified_factors.add(p)
            triple, tests = recover(s, args.target, fs)
            total_planes += 1
            total_tests += tests
            if triple is not None:
                print(f'witness target={args.target} indices={triple} odd_coordinate_sum={2*s+1}', flush=True)
                return
    print(f'target={args.target} odd_abs_sum_min={2*args.start+1} odd_abs_sum_max={2*args.stop-1} planes={total_planes} signed_divisors={total_tests} witnesses=0', flush=True)


if __name__ == '__main__':
    main()
