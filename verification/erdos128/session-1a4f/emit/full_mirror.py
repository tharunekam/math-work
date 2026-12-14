#!/usr/bin/env python3
"""Independently replay every rational/integer leaf of a complete packet.

This uses only mirror.py, never either generator. Complete path order and the
exact source packet hash are checked before arithmetic acceptance is recorded.
"""
import argparse
from fractions import Fraction as Q
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
from mirror import audit, MASKS, HERE, N


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", required=True, type=Path)
    p.add_argument("--expected-sha256", required=True)
    p.add_argument("--integers", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    args = p.parse_args()
    start = time.monotonic()
    raw = args.packet.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == args.expected_sha256
    source = json.loads(raw)
    assert source["alpha"] == "2/5" and source["orientation"] == [[8, 9], [8, 11], [8, 12]]
    base = [[[-(m >> i & 1) for i in range(N)], "-2/5"] for m in MASKS]
    base.append([[int(i < 8) for i in range(N)], "1/2"])
    base.extend([[[int(i == 8) - int(i == j) for i in range(N)], "0"] for j in [9, 11, 12]])
    # Read the original graph source independently, preserving its ordered labels.
    sys.path.insert(0, str(HERE.parent / "inputs"))
    from verify import vega_edges
    edges = [list(e) for e in sorted(vega_edges()) if max(e) < 14]
    totals = dict(leaves=0, splits=0, matrix_entries=0, source_products=0, source_halves=0,
                  scaled_products_used=0, scaled_duals_used=0,
                  max_leaf_denominator_digits=0, largest_row_scale=1)
    leaves = []
    args.output.mkdir(parents=True, exist_ok=True)
    with gzip.open(args.integers, "rt") as integer_lines:
        def visit(node, path, rows):
            if node[0] == "b":
                assert len(node) == 5 and len(node[1]) == N
                totals["splits"] += 1
                a, b = node[1], Q(node[2])
                visit(node[3], path + "0", rows + [[a, str(b)]])
                visit(node[4], path + "1", rows + [[[-x for x in a], str(-b)]])
                return
            assert node[0] == "r" and len(node) == 2
            line = next(integer_lines)
            data = json.loads(line)
            assert data["path"] == path
            packet = dict(edges=edges, source_rows=rows, source_leaf=node[1], **data)
            result = audit(packet)
            totals["leaves"] += 1
            for key in ["matrix_entries", "source_products", "source_halves",
                        "scaled_products_used", "scaled_duals_used"]:
                totals[key] += result[key]
            totals["max_leaf_denominator_digits"] = max(totals["max_leaf_denominator_digits"],
                                                        result["leaf_denominator_digits"])
            totals["largest_row_scale"] = max(totals["largest_row_scale"], result["largest_row_scale"])
            leaves.append(dict(path=path, encoding_line_sha256=hashlib.sha256(line.encode()).hexdigest(),
                               **result))
            if totals["leaves"] % 50 == 0:
                progress = dict(status="running", seconds=round(time.monotonic() - start, 3), **totals)
                (args.output / "progress.json").write_text(json.dumps(progress, indent=2) + "\n")
                print(json.dumps(progress), flush=True)
        visit(source["tree"], "", base)
        assert not integer_lines.read(), "extra integer leaves"
    assert totals["splits"] == totals["leaves"] - 1
    result = dict(status="passed", scope="Independent complete rational/integer arithmetic mirror; Lean verdict separate",
                  source_packet_sha256=args.expected_sha256,
                  integer_stream_sha256=hashlib.sha256(args.integers.read_bytes()).hexdigest(),
                  full_mirror_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  leaf_mirror_sha256=hashlib.sha256((HERE / "mirror.py").read_bytes()).hexdigest(),
                  seconds=round(time.monotonic() - start, 3), **totals)
    (args.output / "leaves.json").write_text(json.dumps(leaves, separators=(",", ":")) + "\n")
    (args.output / "verdict.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
