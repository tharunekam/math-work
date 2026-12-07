"""Replay the four fixed-cutoff residue certificates using only the Python standard library."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def primes_through(cutoff):
    """Generate every prime by trial division without relying on the certificate."""
    primes = []
    for candidate in range(2, cutoff + 1):
        is_prime = True
        for prime in primes:
            if prime * prime > candidate:
                break
            if candidate % prime == 0:
                is_prime = False
                break
        if is_prime:
            primes.append(candidate)
    return primes


def verify(certificate):
    raw = (ROOT / certificate["vector"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == certificate["sha256"]
    vector = json.loads(raw)
    primes = primes_through(vector["last_prime"])
    assert len(primes) == vector["prime_count"] == len(vector["residues"])
    assert primes[-1] == certificate["cutoff"] and len(primes) == certificate["primes"]
    gap = vector["gap"]
    assert gap == certificate["width"] and gap - 1 == certificate["covered"]
    omitted = set(certificate["omitted_zero_based_prime_indices"])
    assert len(omitted) == certificate["omitted_rows"] and all(0 <= i < len(primes) for i in omitted)
    count = bytearray(gap + 1)
    retained = bytearray(gap + 1)
    for i, (p, r) in enumerate(zip(primes, vector["residues"])):
        assert 0 <= r < p
        for n in range(r, gap + 1, p):
            count[n] += 1
            if i not in omitted:
                retained[n] = 1
    assert [n for n, value in enumerate(count) if value == 0] == [0, gap]
    left = certificate["original_translation"]
    right = left + certificate["original_span"]
    assert 0 <= left < right <= gap and all(retained[left + 1 : right])
    assert sum(count) == certificate["incidences"]
    assert count.count(1) == certificate["unique"] and max(count) == certificate["max"]
    return {"width": gap, "covered": gap - 1, "primes": len(primes), "omitted": len(omitted),
            "retained_covered": right - left - 1, "sha256": certificate["sha256"]}


if __name__ == "__main__":
    certificates = json.loads((ROOT / "certificates.json").read_text())
    print(json.dumps([verify(entry) for entry in certificates], indent=2))
