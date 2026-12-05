"""Check the weighted noncover tree using positive integer weight witnesses.
The checker does not consult the search's pivot or reweighting algorithm.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Run without Python assertion stripping")


def fibonacci_mod(indices, p):
    # Independent of all Pisano period tables used by the search.
    a = np.zeros(len(indices), dtype=np.int64)
    b = np.ones(len(indices), dtype=np.int64)
    for bit in range(int(indices.max()).bit_length() - 1, -1, -1):
        c = a * (2 * b - a) % p
        d = (a * a + b * b) % p
        odd = ((indices >> bit) & 1) != 0
        a, b = np.where(odd, d, c), np.where(odd, (c + d) % p, d)
    return a


def verify(trace, packet, expected_parity):
    with trace.open("rb") as stream:
        def read(n):
            data = stream.read(n)
            if len(data) != n:
                raise ValueError("truncated trace")
            return data

        def number(n):
            return int.from_bytes(read(n), "little")

        assert read(4) == b"WAC1" and number(1) == expected_parity
        n = number(4)
        assert n == 32768
        pairs = np.frombuffer(read(8 * n), dtype="<u4").reshape(n, 2).astype(np.int64)
        assert np.all(pairs >= 2)
        s,t = pairs.T
        parity_s, parity_t = fibonacci_mod(s, 2), fibonacci_mod(t, 2)
        assert np.all((parity_s | parity_t) == 1)
        assert np.all((1 + parity_s + parity_t) % 2 == expected_parity)

        prime_list = tuple(packet["core"])
        assert len(prime_list) == len(set(prime_list)) == 51
        assert all(p > 2 and all(p % d for d in range(2, isqrt(p) + 1)) for p in prime_list)
        residues = {p:(fibonacci_mod(s, p) + fibonacci_mod(t, p) ** 2) % p for p in prime_list}
        stats = Counter()

        def check(rows, primes, depth):
            stats["nodes"] += 1
            stats["max_depth"] = max(stats["max_depth"], depth)
            kind = read(1)
            assert len(rows) > 0
            if not primes:
                assert kind == b"X"
                return
            assert kind in (b"P", b"L")
            pivot, length = number(2), number(4)
            assert length == len(rows)
            weights = np.frombuffer(read(2 * length), dtype="<u2").astype(np.int64)
            assert np.all(weights > 0)
            total = int(weights.sum())
            stats["max_weight"] = max(stats["max_weight"], int(weights.max()))
            caps = {}
            pivot_hist = None
            for p in primes:
                hist = np.zeros(p, dtype=np.int64)
                np.add.at(hist, residues[p][rows], weights)
                caps[p] = int(hist.max())
                if p == pivot:
                    pivot_hist = hist
            if kind == b"L":
                slack = total - sum(caps.values())
                assert pivot == 0 and slack > 0
                stats["capacity_leaves"] += 1
                if not stats["min_leaf_slack"] or stats["min_leaf_slack"] > slack:
                    stats["min_leaf_slack"] = slack
                return

            assert pivot in primes
            other = tuple(p for p in primes if p != pivot)
            remaining_bound = sum(caps[p] for p in other)
            required = {r for r in range(pivot)
                        if pivot_hist[r] > 0 and int(pivot_hist[r]) + remaining_bound >= total}
            stats["nonempty_branches_ruled_out_by_threshold"] += sum(
                (0 < int(hits) and int(hits) + remaining_bound < total) for hits in pivot_hist)
            seen = set()
            while (tag := read(1)) == b"R":
                residue = number(2)
                assert residue in required and residue not in seen
                seen.add(residue)
                check(rows[residues[pivot][rows] != residue], other, depth + 1)
            assert tag == b"E" and seen == required
            stats["branch_nodes"] += 1
        check(np.arange(n), prime_list, 0)
        assert stream.read(1) == b""
    return {"parity":expected_parity, "pairs":n, "core":len(prime_list),
            "trace_sha256":sha256(trace.read_bytes()).hexdigest(), "cover":False, **stats}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("trace",type=Path)
    parser.add_argument("packet",type=Path)
    parser.add_argument("parity",type=int,choices=(0,1))
    args = parser.parse_args()
    print(json.dumps(verify(args.trace,json.loads(args.packet.read_text()),args.parity), indent=2))
