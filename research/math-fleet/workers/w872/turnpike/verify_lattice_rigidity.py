"""Verify order-four integer-affine rigidity of four finite Bose--Chowla sets."""

from itertools import combinations_with_replacement, product
from math import gcd, isqrt


PRIME = 65537


def prime_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
        while n % p == 0:
            n //= p
        p += 1
    return factors + ([n] if n > 1 else [])


def bose_marks(q):
    """Use the first root-free x^3+a*x+b and the first primitive generator."""
    assert all(q % d for d in range(2, isqrt(q) + 1))
    a, b = next((a, b) for a, b in product(range(1, q), repeat=2)
                if all((x**3 + a*x + b) % q for x in range(q)))

    def multiply(left, right):
        u, v, w = left
        r, s, t = right
        c3, c4 = v*t + w*s, w*t
        return ((u*r - b*c3) % q, (u*s + v*r - a*c3 - b*c4) % q,
                (u*t + v*s + w*r - a*c4) % q)

    one = (1, 0, 0)

    def power(x, exponent):
        result = one
        while exponent:
            if exponent % 2:
                result = multiply(result, x)
            x = multiply(x, x)
            exponent //= 2
        return result

    order = q**3 - 1
    factors = prime_factors(order)
    generator = next(g for g in product(range(q), repeat=3)
                     if g != (0, 0, 0) and all(power(g, order // p) != one for p in factors))
    marks = []
    field_element = one
    for exponent in range(order):
        if field_element[1:] == (1, 0):
            marks.append(exponent)
        field_element = multiply(field_element, generator)
    assert field_element == one and len(marks) == q
    triples = {sum(t) % order for t in combinations_with_replacement(marks, 3)}
    assert len(triples) == q*(q+1)*(q+2)//6
    return marks


def relation_rank(marks):
    """Stop once true equations certify the rational upper bound n-2."""
    n = len(marks)
    first = {}
    basis = {}
    for indices in combinations_with_replacement(range(n), 4):
        total = sum(marks[i] for i in indices)
        other = first.setdefault(total, indices)
        if other == indices:
            continue
        row = [0] * n
        for positive, negative in zip(indices, other):
            row[positive] += 1
            row[negative] -= 1
        assert sum(row) == 0 and sum(c * a for c, a in zip(row, marks)) == 0
        for i in range(n):
            coefficient = row[i] % PRIME
            if not coefficient:
                continue
            if i not in basis:
                inverse = pow(coefficient, -1, PRIME)
                basis[i] = [(v * inverse) % PRIME for v in row[i:]]
                break
            for k, pivot in enumerate(basis[i], i):
                row[k] -= coefficient * pivot
        if len(basis) == n - 2:
            break
    return len(basis)


def main():
    assert all(PRIME % d for d in range(2, isqrt(PRIME) + 1))
    for q in (19, 31, 43, 61):
        marks = bose_marks(q)
        for removed in (None, *range(q)):
            kept = [a for i, a in enumerate(marks) if i != removed]
            assert gcd(*(a - kept[0] for a in kept)) == 1
            rank = relation_rank(kept)
            assert rank == len(kept) - 2, (q, removed, rank)
        print(f"q={q}: rank {q-2} intact, rank {q-3} after every one of {q} deletions", flush=True)


if __name__ == "__main__":
    main()
