"""Replay the complete sequence of residue changes and both final Jacobsthal witnesses."""
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def primes_through(cutoff):
    primes = []
    for candidate in range(2, cutoff + 1):
        bound = isqrt(candidate)
        divisible = False
        for prime in primes:
            if prime > bound:
                break
            if candidate % prime == 0:
                divisible = True
                break
        if not divisible:
            primes.append(candidate)
    return primes


def cover_interval(rows, left, right):
    multiplicities = bytearray(right - left + 1)
    for prime, residue in rows.items():
        assert 0 <= residue < prime
        first = (residue - left) % prime
        for index in range(first, len(multiplicities), prime):
            multiplicities[index] += 1
    assert multiplicities[0] == multiplicities[-1] == 0
    assert all(multiplicities[1:-1])
    return multiplicities


def replay(folder, case):
    base = json.loads((folder.parent / case["original"]).read_text())
    result = json.loads((folder / case["final"]).read_text())
    primes = primes_through(base["last_prime"])
    assert primes[-1] == base["last_prime"] == result["last_prime"]
    assert len(primes) == base["prime_count"] == result["prime_count"]
    assert len(base["residues"]) == len(result["residues"]) == len(primes)
    initial = dict(zip(primes, base["residues"]))
    gap = base["gap"]
    previous = cover_interval(initial, 0, gap)
    for move in case["moves"]:
        donor = move["donor"]
        private = [n for n in range(initial[donor] or donor, gap, donor) if previous[n] == 1]
        assert private == move["privateSites"]
        assert move["exterior"] in (0, gap)
        patch = dict(move["patch"])
        assert len(patch) == len(move["patch"]) and patch.keys() <= initial.keys()
        rows = initial | patch
        assert rows[donor] == move["exterior"] % donor
        for p, anchor in move["matched"]:
            assert 0 < anchor < gap and rows[p] == anchor % p
        left, right = move["left"], move["right"]
        assert left <= 0 and gap <= right and right - left == move["gap"] > gap
        previous = cover_interval(rows, left, right)
        initial = {p: (residue - left) % p for p, residue in rows.items()}
        gap = right - left
    assert list(initial.values()) == result["residues"] and gap == result["gap"]
    counts = cover_interval(dict(zip(primes, result["residues"])), 0, gap)
    observed = {"cutoff": primes[-1], "prime_count": len(primes), "gap": gap,
                "covered": gap - 1, "holes": [0, gap], "sum": sum(counts),
                "unique": counts.count(1), "max": max(counts)}
    assert case["independent_integer_replay"] == observed
    print(json.dumps(observed, sort_keys=True))


if __name__ == "__main__":
    for case in json.loads((HERE / "moves.json").read_text())["cases"]:
        replay(HERE, case)
