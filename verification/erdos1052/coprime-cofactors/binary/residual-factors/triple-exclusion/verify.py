"""Replay the recursive prime certificates and all four supplier contradictions."""

import json
from math import gcd, prod
from pathlib import Path


def main():
    data = json.loads(Path(__file__).with_name("certificates.json").read_text())
    proven = {2}

    def prime(q):
        if q in proven:
            return
        assert q > 2 and q % 2 == 1
        entry = data["primes"][str(q)]
        g, factors = entry["base"], entry["factors"]
        assert 1 < g < q and len({r for r, _ in factors}) == len(factors)
        for r, exponent in factors:
            assert 2 <= r < q and exponent > 0
            prime(r)
        assert prod(r ** exponent for r, exponent in factors) == q - 1
        assert pow(g, q - 1, q) == 1
        assert all(gcd(pow(g, (q - 1) // r, q) - 1, q) == 1 for r, _ in factors)
        proven.add(q)

    for key in data["primes"]:
        prime(int(key))

    groups = {2657: [], 3761: []}
    for chain in data["obstructions"]:
        p = chain["p"]
        prime(p)
        recipient = chain["recipient"]
        prime(recipient)
        forced = set(chain["seeds"])
        exceptional = {recipient}
        for q in forced:
            prime(q)
            assert pow(4, 3 * p, q) == q - 1
        for q, r in chain["edges"]:
            prime(r)
            assert q in forced and (q + 1) % r == 0
            exceptional.add(q)
            forced.add(r)
        donors = chain["donors"]
        assert len(donors) in (1, 2) and len(set(donors)) == len(donors)
        divisor = recipient ** (3 - len(donors))
        assert all(q in forced and (q + 1) % divisor == 0 for q in donors)
        exceptional.update(donors)
        groups[p].append(exceptional)
    for p, pair in groups.items():
        assert len(pair) == 2 and pair[0].isdisjoint(pair[1])
        print(p, *(sorted(s) for s in pair))
    for p, limit, expected in [(2657, 159421, [159421]),
                               (3761, 781505713, [91211773, 781505713])]:
        hits = [q for q in range(4 * p + 1, limit + 1, 4 * p)
                if pow(4, 3 * p, q) == q - 1]
        assert hits == expected
        print(p, "divisors in the progression:", hits)
    print(len(proven), "distinct certified primes including 2")


if __name__ == "__main__":
    main()
