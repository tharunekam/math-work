"""Construct the residue blocks in the arbitrary-prefix Sidon extension theorem."""

import argparse
from itertools import combinations, combinations_with_replacement, product
import json
from math import isqrt


def prime_after(lower):
    p = lower + 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


def primitive_powers(p):
    for generator in range(2, p):
        powers = [1]
        value = generator
        while value != 1:
            powers.append(value)
            value = value * generator % p
        if len(powers) == p - 1:
            return generator, powers
    raise ValueError("primitive root not found")


def sidon(marks):
    sums = [a + b for a, b in combinations_with_replacement(marks, 2)]
    return len(sums) == len(set(sums))


def extension(prefix, n, w, m):
    if prefix != sorted(set(prefix)) or any(x < 0 for x in prefix) or not sidon(prefix):
        raise ValueError("expected a strictly increasing finite Sidon prefix of natural numbers")
    if min(n, w, m) < 1:
        raise ValueError("n, w and m must be positive")
    B = max([1, *prefix])
    diffs = {b-a for a,b in combinations(prefix, 2) if b-a < m}
    U = max(n*w, len(diffs) + 1)
    p = prime_after(2*U)
    g, powers = primitive_powers(p)
    logs = {x:i for i,x in enumerate(powers)}
    M = p*(p-1)
    deleted = set()
    for d in diffs:
        # For c_i-c_j=d mod M, g^i / g^j = g^(d mod (p-1))
        # and g^i-g^j = d mod p. These determine the ordered pair.
        ratio = powers[d % (p-1)]
        if ratio == 1 or d % p == 0:
            continue
        low = d * pow(ratio-1, -1, p) % p
        high = ratio * low % p
        deleted.add(logs[high])
    survivors = sorted(i+(p-1)*((i-value)%p) for i,value in enumerate(powers) if i not in deleted)
    t = len(survivors)
    if t < n*w:
        raise ArithmeticError("insufficient surviving residues")
    # In the gaps between marks the cumulative excess decreases, so
    # there is a minimum immediately before an occupied residue.
    index = min(range(t), key=lambda i: M*i-t*survivors[i])
    phase = survivors[index]
    rotated = sorted((x-phase) % M for x in survivors)
    K, r = 3*m + 6*B, m + 2*B
    def image(x):
        return K*(x//m) + r + x % m
    blocks = [[image(x) for x in rotated[j*w:(j+1)*w]] for j in range(n)]
    return {"prime":p, "generator":g, "period":M, "phase":phase, "survivors":t,
            "forbidden_gaps":len(diffs), "deleted":len(deleted),
            "U":U, "B":B, "K":K, "r":r, "blocks":blocks, "rotated":rotated}


def self_test():
    cases, certificates = 0, 0
    for size in range(5):
        for fixed in combinations(range(9), size):
            prefix = list(fixed)
            if not sidon(prefix):
                continue
            for n, w in [(1,1), (2,2), (3,2)]:
                for m in [1, 2, 3, 7, 2*max([1, *prefix])+3]:
                    result = extension(prefix,n,w,m)
                    cases += 1
                    t, M = result["survivors"], result["period"]
                    for i, raw in enumerate(result["rotated"]):
                        assert t*raw < (i+1)*M
                    for tail in product(*result["blocks"]):
                        marks = [*prefix, *tail]
                        assert marks == sorted(set(marks)) and sidon(marks)
                        for j,x in enumerate(tail):
                            assert m*x < m*result["r"] + 8*result["K"]*w*result["U"]*(j+1)
                        certificates += 1
    print(f"{cases} parameter instances, {certificates} complete choices checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--prefix", type=int, nargs="*", default=[])
    parser.add_argument("--append", type=int, default=4)
    parser.add_argument("--block-size", type=int, default=1)
    parser.add_argument("--m", type=int, default=1)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        output = extension(args.prefix, args.append, args.block_size, args.m)
        del output["rotated"]
        print(json.dumps(output, indent=2))
