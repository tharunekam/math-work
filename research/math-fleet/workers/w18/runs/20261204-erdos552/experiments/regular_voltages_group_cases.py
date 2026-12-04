#!/usr/bin/env python3
"""Finite nonabelian group cases for regular_voltages.py's exact search."""
import argparse
import hashlib
import json
from pathlib import Path

from regular_voltages import group, search, validate


def dihedral(q):
    assert q >= 6 and q % 2 == 0
    m = q // 2
    labels = [(r, s) for s in range(2) for r in range(m)]
    table = [[(r + (-1)**s * t) % m + ((s + u) % 2) * m
              for t, u in labels] for r, s in labels]
    inv = [next(j for j in range(q)
                if table[i][j] == table[j][i] == 0) for i in range(q)]
    return labels, table, inv


def main():
    p = argparse.ArgumentParser()
    p.add_argument("q", type=int)
    p.add_argument("--seconds", type=float, default=30)
    p.add_argument("--nodes", type=int, default=100000000)
    p.add_argument("--output", required=True)
    p.add_argument("--field8-control", action="store_true")
    args = p.parse_args()
    if args.field8_control:
        assert args.q == 8
        labels, table, inv = group("elementary2", 8)
        def mul(x, y):
            ans = 0
            while y:
                if y & 1:
                    ans ^= x
                y >>= 1
                x <<= 1
                if x & 8:
                    x ^= 0b1011  # irreducible X^3+X+1 over F2
            return ans
        matrix = [[-1 if i == j else mul(i, j)
                   for j in range(8)] for i in range(8)]
        extra = {"status": "EXPLICIT_FIELD_CONTROL", "matrix": matrix,
                 "independent_graph_validation": validate(matrix, table, inv)}
        name = "elementary2_field8"
    else:
        labels, table, inv = dihedral(args.q)
        extra = search(args.q, table, inv, args.seconds, args.nodes)
        name = "dihedral"
    result = {"group": name, "q": args.q,
              "group_elements": labels, "multiplication_table": table,
              "inverse_table": inv,
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "search_source_sha256": hashlib.sha256(
                  Path(__file__).with_name("regular_voltages.py").read_bytes()).hexdigest(),
              "requested_seconds": args.seconds, "node_limit": args.nodes,
              "formal_status": "NOT_LEAN_CERTIFIED"}
    result.update(extra)
    Path(args.output).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
