from math import isqrt, lcm, prod
from pathlib import Path
import hashlib
import json


def audit():
    directory = Path(__file__).resolve().parent
    certificate = json.loads((directory / "stripe-1680-hierarchical.json").read_text())
    proof = json.loads((directory / "stripe-1680-power29.json").read_text())
    rows = certificate["rows"]
    # The root and modulus are reconstructed from the independent 607-row certificate.
    modulus = 6 * prod(row[0] for row in rows)
    multiplier = int(proof["multiplier"])
    assert str(multiplier) == certificate["seed"]
    assert str(modulus) == certificate["modulus"] == proof["modulus"]
    assert 0 < multiplier < modulus
    assert multiplier % 6 == 1
    for p, n, a, b, c, g in rows:
        assert pow(g, n, p) == 1
        assert pow(g, c, p) * multiplier % p == p - 1
    exponent = lcm(2, *(row[1] for row in rows))
    assert exponent == int(proof["common_exponent"])
    assert pow(multiplier, exponent, modulus) == 1
    degree = int(proof["degree"])
    inverse = pow(degree, -1, exponent)
    assert inverse == int(proof["inverse_exponent"])
    root = pow(multiplier, inverse, modulus)
    assert root == int(proof["root_seed"])
    assert pow(root, degree, modulus) == multiplier
    # Show minimality for this exact CRT class among odd *prime* degrees.
    obstructions = {}
    for q in (3, 5, 7, 11, 13, 17, 19, 23):
        witness = next(p for p, *_ in rows
                       if (p - 1) % q == 0 and pow(multiplier, (p - 1) // q, p) != 1)
        assert all(witness % d for d in range(2, isqrt(witness) + 1))
        obstructions[q] = witness
    print("verified degree, row count, common exponent, inverse", degree, len(rows), exponent, inverse)
    print("root SHA-256 (ASCII decimal)", hashlib.sha256(str(root).encode()).hexdigest())
    print("smaller odd prime degrees and obstructing moduli", obstructions)


if __name__ == "__main__":
    audit()
