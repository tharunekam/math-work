"""Replay every residue edit and both endpoints using elementary integer arithmetic."""
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent

def read(path):
    return json.loads(path.read_text(encoding="utf-8"))

def primes_through(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = bytes((n-p*p)//p + 1)
    return [p for p in range(2, n+1) if sieve[p]]

def tally(primes, residues, gap):
    counts = bytearray(gap + 1)
    for p, residue in zip(primes, residues, strict=True):
        assert 0 <= residue < p
        for j in range(residue, gap+1, p):
            counts[j] += 1
    assert counts[0] == counts[gap] == 0
    assert counts.count(0) == 2
    return {"incidences":sum(counts), "single":counts.count(1), "max":max(counts)}

def verify(case):
    base = read(HERE.parent / case["base"])
    dest = read(HERE / case["final"])
    primes = primes_through(base["last_prime"])
    assert len(primes) == base["prime_count"] == dest["prime_count"]
    assert primes[-1] == dest["last_prime"]
    index = {p:i for i,p in enumerate(primes)}
    residues, gap = base["residues"][:], base["gap"]
    tally(primes,residues,gap)
    for step, edit in enumerate(case["moves"],1):
        left, right = edit["left"], edit["right"]
        assert left <= 0 and gap <= right
        assert len({p for p, _ in edit["patch"]}) == len(edit["patch"])
        for p, residue in edit["patch"]:
            assert p in index and 0 <= residue < p
            residues[index[p]] = residue
        residues = [(r-left)%p for r,p in zip(residues,primes)]
        gap = right-left
        counts = tally(primes,residues,gap)
    assert gap == dest["gap"] and residues == dest["residues"]
    for key, value in counts.items():
        assert case["stats"][key] == value
    print(f"{len(primes)} primes through {primes[-1]}, {len(case['moves'])} transitions, "
          f"{gap-1} covered, {counts}")

if __name__ == "__main__":
    for c in read(HERE / "moves.json"):
        verify(c)
