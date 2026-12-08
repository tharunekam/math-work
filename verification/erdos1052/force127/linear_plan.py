"""Generate the two force127 Lean opcode plans with the W20 singleton-half test.

Pass a math-work checkout at 0d80531ab925f2e98ed29b8a102865edff64a1df.
The exact W20 primality-screen result determines the ordering of all children.
"""
import argparse
import gzip
import json
import sys
from pathlib import Path

ROOTS = {
    "no107": ((3, 3, 3, 3, 31, 47), 20, 191),
    "with107": ((3, 31, 47, 107), 22, 281),
}
parser = argparse.ArgumentParser()
parser.add_argument("root", choices=ROOTS)
parser.add_argument("checkout", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
w20 = args.checkout / "research/math-fleet/workers/w20/runs/20261204-erdos1052-force383"
sys.path.insert(0, str(w20 / "mathematics"))
from singleton_half_search import Stats, children, ratio, singleton_half

rows = []
stats = Stats()


def visit(state):
    index = len(rows)
    row = {"s": state, "kids": None}
    rows.append(row)
    numerator, denominator = ratio(state)
    if not singleton_half(state, numerator, denominator):
        successors, error = children(state, numerator, denominator, stats)
        if error:
            raise ValueError(f"Unclosed state {state}: {error}")
        row["kids"] = [visit(child) for _, child in successors]
    return index


visit(ROOTS[args.root])
report = {"root": args.root, "open": [], "states": rows}
args.output.mkdir(parents=True, exist_ok=True)
data = json.dumps(report, separators=(",", ":")).encode()
(args.output / (args.root + ".plan.json.gz")).write_bytes(gzip.compress(data, mtime=0))
print(f"{args.root}: {len(rows)} nodes")
