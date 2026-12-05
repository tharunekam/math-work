"""Verify every lower-bound search and its explicit matching upper witness."""
import json
from math import isqrt
from pathlib import Path


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def excludes(k, width, cutoff):
    """Normalize the first point to zero. Parity then forces all coordinates to be even."""
    values = tuple(range(0, width + 1, 2))
    old = primes(cutoff)[1:]
    calls = 0

    def search(candidates, depth):
        nonlocal calls
        calls += 1
        if len(candidates) < k:
            return False
        if depth == len(old):
            return True
        p = old[depth]
        counts = [0] * p
        for t in candidates:
            counts[t % p] += 1
        if 0 in counts:
            return search(candidates, depth + 1)
        # A tuple containing zero cannot omit residue zero. Every other class is possible.
        for r in range(1, p):
            if len(candidates) - counts[r] >= k:
                after = tuple(t for t in candidates if t % p != r)
                if search(after, depth + 1):
                    return True
        return False

    return not search(values, 0), calls


def verify():
    root = Path(__file__).resolve().parent
    rows = json.loads((root / "exact-pair-thresholds.json").read_text())
    expected = {(a, b) for b in range(2, 46) for a in range(2, b + 1)}
    assert len(rows) == len(expected) == 990
    total = 0
    for a, b, baseline, width, lower_nodes, _, witness in rows:
        assert (a, b) in expected
        expected.remove((a, b))
        k = a + b - 1
        assert baseline <= width and width % 2 == 0
        assert len(witness) == k and sorted(set(witness)) == witness
        assert witness[0] == 0 and witness[-1] == width
        assert all(len({v % p for v in witness}) < p for p in primes(b))
        ok, nodes = excludes(k, width - 2, b)
        assert ok and nodes == lower_nodes, (a, b, width, ok, nodes, lower_nodes)
        total += nodes
    assert not expected
    for obj in json.loads((root / "clipped-59-by-cutoff.json").read_text()):
        cutoff, width, witness = obj["cutoff"], obj["diameter"], obj["witness"]
        assert len(set(witness)) == len(witness) == 59
        assert sorted(witness) == witness and witness[0] == 0 and witness[-1] == width
        assert all(len({v % p for v in witness}) < p for p in primes(cutoff))
        assert excludes(59, width - 2, cutoff)[0]
    print(f"990 exact thresholds and witnesses accepted; {total} independently replayed lower nodes.")


if __name__ == "__main__":
    verify()
