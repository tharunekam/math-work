"""Construct incompatible projected pairs in every prime fibre while leaving 0 uncovered."""

from collections import defaultdict
from hashlib import sha256
from itertools import product
from math import prod


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
L = 3 * prod(PRIMES)
DIVISORS = sorted(prod(p**e for p, e in zip(PRIMES, powers))
                  for powers in product(range(3), *[range(2)] * 9)
                  if any(powers))


def crt(constraints):
    a, width = 0, 1
    for q, b in sorted(constraints.items()):
        a += width * ((b - a) * pow(width, -1, q) % q)
        width *= q
    return a


def main():
    constraints = defaultdict(dict)
    for m in DIVISORS:
        if m % 9 == 0:
            parity = sum(m % q == 0 for q in PRIMES[1:]) % 2
            constraints[m][9] = 1 + 3 * parity
    witness = []
    for r, q in enumerate((5, 7, 11)):
        constraints[3*q].update({3: r, q: 2})
        witness.append((3, r, q))
    for p in PRIMES[1:]:
        other = [q for q in PRIMES[1:] if q != p]
        for r in range(p):
            d = 9 * prod(q for i, q in enumerate(other) if r >> i & 1)
            constraints[d*p][p] = r
            witness.append((p, r, d))
    residues = {m: crt(constraints[m]) if constraints[m] else 1 for m in DIVISORS}
    assert len(DIVISORS) == 1535
    assert all(0 < a < m for m, a in residues.items())
    checks = set()
    for p, r, d in witness:
        assert d % p and d in residues and d*p in residues
        assert residues[d*p] % p == r
        assert residues[d*p] % d != residues[d] % d
        checks.add((p, r))
    assert checks == {(p, r) for p in PRIMES for r in range(p)}
    for p in PRIMES:
        pairs = sum(d % p != 0 and d*p in residues for d in DIVISORS)
        assert pairs == (511 if p == 3 else 767)
    rows = "".join(f"{m},{residues[m]}\n" for m in DIVISORS).encode("ascii")
    chosen = "".join(f"{p},{r},{d}\n" for p, r, d in witness).encode("ascii")
    print(f"period {L}; moduli {len(residues)}; prime fibres {len(checks)}; uncovered integer 0")
    print("modulus,residue rows SHA-256", sha256(rows).hexdigest())
    print("prime,fibre,cofactor rows SHA-256", sha256(chosen).hexdigest())


if __name__ == "__main__":
    main()
