"""Check every odd prime through 109 against the triple-stride construction."""
from itertools import combinations, combinations_with_replacement
from math import isqrt


def count_distinct_sums(marks):
    sums = {a + b for a, b in combinations_with_replacement(marks, 2)}
    count = len(marks) * (len(marks) + 1) // 2
    assert len(sums) == count
    return count


def ruzsa_block(p):
    root = next(a for a in range(2, p) if len({pow(a, i, p) for i in range(p - 1)}) == p - 1)
    modulus = p * (p - 1)
    block = [
        next(b for b in range(i, modulus, p - 1) if b % p == pow(root, i, p))
        for i in range(p - 1)
    ]
    return block


def verify_prime(p, prefix):
    block = ruzsa_block(p)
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


def grade_three(p):
    block = ruzsa_block(p)
    gaps = {abs(x - y) for x, y in combinations(block, 2)}
    strides = [p**a * (p - 1)**b for a in range(4) for b in range(4 - a)]
    scaled_gaps = {q * d for q in strides for d in gaps}
    assert len(scaled_gaps) == 10 * len(gaps)
    return len(scaled_gaps)


def fixed_prime_copies(p):
    block = ruzsa_block(p)
    gaps = {abs(x - y) for x, y in combinations(block, 2)}

    def in_semigroup_gaps(delta):
        assert delta > 0
        for factor in [p, p - 1]:
            while delta % factor == 0:
                delta //= factor
        return delta in gaps

    old = []
    for grade in range(4):
        for a in range(grade + 1):
            q = p**a * (p - 1)**(grade-a)
            incoming = [q * x for x in block]
            shift = 2 * max(old, default=0) + max(incoming) + 1
            while any(in_semigroup_gaps(shift + x - y) for x in incoming for y in old):
                shift += 1
            old.extend(shift + x for x in incoming)
            count_distinct_sums(old)
    return len(old)


def main():
    primes = [p for p in range(3, 110) if all(p % d for d in range(2, isqrt(p) + 1))]
    count = sum(verify_prime(p, [0, 1, 4, 10, 12, 17]) for p in primes)
    families = sum(grade_three(p) for p in primes)
    fixed = [fixed_prime_copies(p) for p in [3, 5, 7, 11]]
    print(f"{len(primes)} prime scales, {count} verified unordered triple-gadget sums")
    print(f"{families} distinct positive gaps in the grade-three families")
    print(f"Ten full translates at each fixed prime 3, 5, 7, 11: {fixed} marks")


if __name__ == "__main__":
    main()
