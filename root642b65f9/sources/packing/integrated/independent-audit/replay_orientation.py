#!/usr/bin/env python3
"""Independent replay of an A350417 horizontal orientation refutation.

This file does not import the certificate producer or its search code.
It proves only the geometric impossibility of the listed fixed schedules;
enumeration completeness is a separate obligation.
"""
import argparse
import hashlib
import json
from pathlib import Path


def verify_one(schedule, tree):
    width = schedule["width"]
    horizon = schedule["residual_target"]
    jobs = [(b["time"], s) for b in schedule["batches"] for s in b["sides"]]
    assert len({s for _, s in jobs}) == len(jobs)
    assert all(0 < s < width and 0 <= y < horizon for y, s in jobs)
    counts = {"splits": 0, "leaves": 0, "max_depth": 0}

    def go(node, edges, depth):
        assert isinstance(node, list)
        counts["max_depth"] = max(counts["max_depth"], depth)
        if len(node) == 1:
            chain = node[0]
            assert isinstance(chain, list) and chain
            assert all(type(i) is int and 0 <= i < len(jobs) for i in chain)
            assert all((i, j) in edges for i, j in zip(chain, chain[1:]))
            # Along the chain x_next >= x_current + side_current.
            # With x_first >= 0 and x_last+side_last <= width this implies
            # sum(side_current) <= width, contradicting the exact check.
            assert sum(jobs[i][1] for i in chain) > width
            counts["leaves"] += 1
            return
        assert len(node) == 4
        i, j, left, right = node
        assert type(i) is int and type(j) is int and 0 <= i < len(jobs) and 0 <= j < len(jobs) and i != j
        yi, si = jobs[i]
        yj, sj = jobs[j]
        # This integer y witnesses simultaneous occupancy below the target.
        y = max(yi, yj)
        assert y < min(yi + si, yj + sj, horizon)
        counts["splits"] += 1
        go(left, edges | {(i, j)}, depth + 1)
        go(right, edges | {(j, i)}, depth + 1)

    go(tree, set(), 0)
    assert counts["leaves"] == counts["splits"] + 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("traces", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    assert __debug__
    traces = json.loads(args.traces.read_text())
    trees = json.loads(args.certificate.read_text())
    assert len(traces) == len(trees) == 79
    results = [verify_one(s, t) for s, t in zip(traces, trees, strict=True)]
    # A fake no-edge leaf and a self-pair split must both be rejected.
    rejected = 0
    for fake in [[[0]], [0, 0, [[0]], [[0]]]]:
        try:
            verify_one(traces[0], fake)
        except AssertionError:
            rejected += 1
    assert rejected == 2
    report = {
        "status": "ALL_LISTED_ORIENTATION_REFUTATIONS_REPLAYED",
        "scope": "79 fixed schedules impossible; enumeration completeness is separate",
        "trace_sha256": hashlib.sha256(args.traces.read_bytes()).hexdigest(),
        "certificate_sha256": hashlib.sha256(args.certificate.read_bytes()).hexdigest(),
        "replay_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "schedules": len(results), "splits": sum(r["splits"] for r in results),
        "leaves": sum(r["leaves"] for r in results),
        "max_depth": max(r["max_depth"] for r in results),
        "tamper_controls_rejected": rejected,
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
