"""Regenerate all prime labels and test every marked and unmarked integer."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

def verify(record):
    raw = (HERE / record["vector"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == record["sha256"]
    data = json.loads(raw)
    primes = []
    for n in range(2, data["last_prime"] + 1):
        is_prime = True
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                is_prime = False
                break
        if is_prime:
            primes.append(n)
    assert primes[-1] == data["last_prime"]
    assert len(primes) == data["prime_count"] == len(data["residues"])
    counts = bytearray(data["gap"] + 1)
    for p, residue in zip(primes, data["residues"], strict=True):
        assert 0 <= residue < p
        for n in range(residue, len(counts), p):
            counts[n] += 1
    assert [n for n,v in enumerate(counts) if v == 0] == [0, data["gap"]]
    assert sum(counts) == record["incidences"]
    assert counts.count(1) == record["single"]
    assert max(counts) == record["max"]
    assert data["gap"]-1 == record["interior_covered"]
    print(f'{len(primes)} primes, all {data["gap"]-1} interior sites covered')

if __name__ == "__main__":
    for entry in json.loads((HERE/"verified.json").read_text()):
        verify(entry)
