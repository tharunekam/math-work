"""Verify every wheel prime by full recursive Lucas/Pratt certificates with Python integers."""

import json
from math import gcd, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent


def verify_primes(requested):
    records = json.loads((HERE / "pratt-certificates.json").read_text())
    proven = {2}
    for p, record in sorted((int(s), v) for s, v in records.items()):
        fact = [(int(q), e) for q, e in record["factors"].items()]
        assert p >= 3 and fact and all(q in proven and e >= 1 for q, e in fact)
        assert prod(q**e for q, e in fact) == p - 1
        a = record["witness"]
        assert 1 < a < p and pow(a, p - 1, p) == 1
        assert all(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q, e in fact)
        proven.add(p)
    assert set(requested) <= proven
    return len(proven)


if __name__ == "__main__":
    requested = {int(p) for p in json.loads((HERE / "weighted-joint-55.json").read_text())}
    total = verify_primes(requested)
    print(f"Proved all {len(requested)} requested wheel primes, using {total} primes including 2 in the certificate tree.")
