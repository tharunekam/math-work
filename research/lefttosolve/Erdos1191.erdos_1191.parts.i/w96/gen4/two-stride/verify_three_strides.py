"""Check every odd prime through 109 against the triple-stride construction."""
from itertools import combinations, combinations_with_replacement
from math import isqrt


def count_distinct_sums(marks):
    sums = {a + b for a, b in combinations_with_replacement(marks, 2)}
    count = len(marks) * (len(marks) + 1) // 2
    assert len(sums) == count
    return count


def verify_prime(p, prefix):
    root = next(a for a in range(2, p) if len({pow(a, i, p) for i in range(p - 1)}) == p - 1)
    modulus = p * (p - 1)
    block = [
        next(b for b in range(i, modulus, p - 1) if b % p == pow(root, i, p))
        for i in range(p - 1)
    ]
    diffs = {abs(x - y) for x, y in combinations(block, 2)}
    assert len(diffs) == len(block) * (len(block) - 1) // 2
    assert all(d % p and d % (p - 1) for d in diffs)
    length = 3 * p**3
    parameters = [(0, 1), (length, p - 1), (3 * length, p)]
    marks = [u + q * x for u, q in parameters for x in block]
    count = count_distinct_sums(marks)
    old_gaps = {b - a for a, b in combinations(prefix, 2)}
    removed = {max(x, y) for x, y in combinations(marks, 2) if abs(x - y) in old_gaps}
    kept = [x for x in block if all(u + q * x not in removed for u, q in parameters)]
    assert len(block) - len(kept) <= len(removed) <= len(old_gaps)
    shift = 2 * max(prefix) + max(marks) + 2
    count_distinct_sums(prefix + [shift + x for x in marks if x not in removed])
    return count


def main():
    primes = [p for p in range(3, 110) if all(p % d for d in range(2, isqrt(p) + 1))]
    count = sum(verify_prime(p, [0, 1, 4, 10, 12, 17]) for p in primes)
    print(f"{len(primes)} prime scales, {count} verified unordered gadget sums")


if __name__ == "__main__":
    main()
