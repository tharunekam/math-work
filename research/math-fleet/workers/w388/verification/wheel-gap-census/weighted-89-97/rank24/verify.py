"""Independent exact replay of the half-interval certificates.

The 117 indices are the 117 sites of one parity left by the row modulo two.
A prime greater than 116 can hit at most one index. A distinct proxy prime
above 116 therefore reproduces all its effective choices on these sites.
"""

from itertools import product
from pathlib import Path
import hashlib
import json
from math import gcd, prod

HERE = Path(__file__).resolve().parent
BASE = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 73, 89, 101]


def check_lower(data):
    witness = data["publishedWitness"]
    support = dict(witness["fullRows"])
    left = int(witness["leftUnit"])
    modulus = int(witness["modulus"])
    assert len(support) == 24 and modulus == prod(support)
    assert all(gcd(p, prod(q for q in support if q != p)) == 1 for p in support)
    assert all(p >= 2 and all(p % v for v in range(2, p)) for p in support)
    assert all((left + residue) % prime == 0 for prime, residue in support.items())
    assert [i for i in range(237) if gcd(left + i, modulus) == 1] == [0, 236]
    old = {p: r for p, r in support.items() if p not in {67, 79, 83}}
    assert sorted(old) == data["compulsoryPrimeSet"]
    remaining = [i for i in range(237) if all(i % p != r for p, r in old.items())]
    assert remaining == [0, 54, 116, 120, 212, 236]


def check_negative(filename, extra, expected_hash):
    raw = (HERE / filename).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected_hash
    trees = json.loads(raw)
    internal = leaves = 0
    margins = []

    def visit(node, sites, rows):
        nonlocal internal, leaves
        if isinstance(node, dict):
            assert set(node) == {"p", "r", "on", "off"}
            p, r = node["p"], node["r"]
            assert r in rows[p]
            internal += 1
            visit(node["on"], [s for s in sites if s % p != r],
                  {q: choices for q, choices in rows.items() if q != p})
            visit(node["off"], sites, {**rows, p: rows[p] - {r}})
            return
        assert isinstance(node, list) and len(node) == len(sites)
        assert all(type(w) is int and w >= 0 for w in node)
        maximum = 0
        for q, choices in rows.items():
            weights = [0] * q
            for n, w in zip(sites, node):
                weights[n % q] += w
            maximum += max((weights[r] for r in choices), default=0)
        gap = sum(node) - maximum
        assert gap > 0
        leaves += 1
        margins.append(gap)

    assert len(trees) == 105
    for residues in product(range(3), range(5), range(7)):
        sites = [s for s in range(1, 118)
                 if all(s % p != r for p, r in zip((3, 5, 7), residues))]
        visit(trees["".join(map(str, residues))], sites,
              {p: set(range(p)) for p in BASE + extra})
    return {"internal": internal, "leaves": leaves,
            "minimum_margin": min(margins), "maximum_margin": max(margins)}


def check_positive(witness, extra):
    choices = dict(witness)
    assert set(choices) == set([3, 5, 7] + BASE + extra)
    assert all(type(r) is int and 0 <= r < p for p, r in choices.items())
    assert all(any(s % p == r for p, r in choices.items()) for s in range(1, 118))


def main():
    data = json.loads((HERE / "mandatory-core.json").read_text())
    check_lower(data)
    print("Original 236-gap witness and its 21 fixed rows verified.")
    print(check_negative("mandatory-core-weights.json", [127, 131, 137], data["treeSha256"]))
    families = HERE / "one-small-prime.json"
    if families.exists():
        for q, case in json.loads(families.read_text()).items():
            extra = [127, 131, int(q)]
            if case["type"] == "positive":
                check_positive(case["classes"], extra)
                print("Positive", q)
            else:
                print("Negative", q, check_negative(case["file"], extra, case["sha256"]))


if __name__ == "__main__":
    main()
