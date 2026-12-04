"""Compute H^1(S6, F2^6/<111111>) from the five adjacent transpositions."""
import json


def rank(vectors):
    basis = {}
    for x in vectors:
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        if x:
            basis[x.bit_length()] = x
    return len(basis)


def action(i, v):
    # Coordinates in the quotient use the lift whose sixth coordinate is zero.
    if ((v >> i) ^ (v >> (i + 1))) & 1:
        v ^= 3 << i
    return (v ^ 63 if v & 32 else v)


relations = [(i, i) for i in range(5)]
relations += [(i, j) * 2 for i in range(5) for j in range(i + 2, 5)]
relations += [(i, i + 1) * 3 for i in range(4)]


def constraints(data):
    values = [(data >> (5*i)) & 31 for i in range(5)]
    result = 0
    for word in relations:
        x = 0
        for i in reversed(word):
            x = action(i, x) ^ values[i]
        result = (result << 5) | x
    return result


def coboundary(v):
    return sum((v ^ action(i, v)) << (5*i) for i in range(5))


r = rank(constraints(1 << i) for i in range(25))
boundaries = [coboundary(1 << i) for i in range(5)]
assert all(constraints(v) == 0 for v in boundaries)
assert r == 20 and rank(boundaries) == 5
print(json.dumps(dict(generators=5, relations=len(relations), unknown_bits=25,
                      relation_rank=r, cocycle_dimension=25-r,
                      coboundary_dimension=rank(boundaries), h1_dimension=0),
                 indent=2))
