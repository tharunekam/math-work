"""Check individual factor certificates and, optionally, two raw exhaustive sieve outputs."""

from math import isqrt, prod
import json
from pathlib import Path
import sys

PACKET = Path(__file__).resolve().parent


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify_certificates(record):
    for witness in record["independently_factored_witnesses"]:
        prime_union = set()
        start = witness["start"]
        entries = witness["factorizations"]
        if len(entries) != 5:
            raise ValueError("A witness must consist of five consecutive integers")
        for offset, entry in enumerate(entries):
            factors = {int(p): a for p, a in entry["prime_powers"].items()}
            if any(a < 1 or not prime(p) for p, a in factors.items()):
                raise ValueError(f"Invalid prime power at start {start}")
            value = prod(p**a for p, a in factors.items())
            if value != start + offset or value != entry["integer"]:
                raise ValueError(f"Factor product disagrees at {start + offset}")
            prime_union.update(factors)
        index = witness["number_of_distinct_primes"]
        if len(prime_union) != index or start != record["first_occurrences"][str(index)]:
            raise ValueError(f"Recorded prime count or start disagrees for index {index}")
        print(f"{index} distinct primes at start {start}")
        published = record["table_constraints"][str(index)]
        if isinstance(published, int) and start >= published:
            raise ValueError(f"Witness does not establish the recorded correction at {index}")


def read_firsts(path, low, high):
    values = {}
    previous = low - 1
    for line in path.read_text().splitlines():
        index, value = map(int, line.split())
        if index in values or not previous < value <= high:
            raise ValueError(f"Unexpected sieve record in {path}: {line}")
        values[index] = value
        previous = value
    return values


def verify_sieve_outputs(record, paths):
    expected = {int(k): v for k, v in record["first_occurrences"].items()}
    boundary = 5_000_000_000
    left = read_firsts(paths[0], 1, boundary)
    right = read_firsts(paths[1], boundary + 1, 12_000_000_000)
    merged = dict(right)
    merged.update(left)
    if merged != expected:
        raise ValueError("Replayed minima differ from the saved record")
    print("All first occurrences on starts 1 through 12000000000 match.")


if __name__ == "__main__":
    record = json.loads((PACKET / "a396018-results.json").read_text())
    verify_certificates(record)
    if sys.argv[1:]:
        if len(sys.argv) != 3:
            sys.exit("Usage: python3 verify.py [first-range.txt second-range.txt]")
        verify_sieve_outputs(record, [Path(name) for name in sys.argv[1:]])
