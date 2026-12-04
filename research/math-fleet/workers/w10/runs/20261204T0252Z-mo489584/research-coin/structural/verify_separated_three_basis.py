"""Verify the finite cyclic witness with ordinary set arithmetic or bitsets."""

from itertools import combinations_with_replacement


LABELS = (
    "1101111110010010100110111011100010110100000100110110101101101000011"
    "000000110011111010110001001011000"
)


def sumset(left, right, modulus):
    return {(a + b) % modulus for a in left for b in right}


def build():
    prime = 101
    k = prime * (prime - 1)
    modulus = 2 * k
    residues = [
        i + 100 * ((i - pow(2, i, prime)) % prime)
        for i in range(prime - 1)
    ]
    assert len(LABELS) == len(residues)
    base = {
        b + k * int(label)
        for b, label in zip(residues, LABELS)
    }
    pairs = sumset(base, base, modulus)
    triples = sumset(base, pairs, modulus)
    assert len(pairs) == len(list(combinations_with_replacement(base, 2)))
    assert pairs.isdisjoint({(t + k) % modulus for t in pairs})
    assert triples == set(range(modulus))
    return base, k


if __name__ == "__main__":
    a, k = build()
    modulus = 8 * k
    c = {(4 * x + shift) % modulus for x in a for shift in (0, 4 * k + 1)}
    pairs = sumset(c, c, modulus)
    triples = sumset(c, pairs, modulus)
    assert len(c) == 200
    assert pairs.isdisjoint({(t + 1) % modulus for t in pairs})
    assert triples == set(range(modulus))
    print(f"modulus={modulus}, |C|={len(c)}, |2C|={len(pairs)}, |3C|={len(triples)}")
