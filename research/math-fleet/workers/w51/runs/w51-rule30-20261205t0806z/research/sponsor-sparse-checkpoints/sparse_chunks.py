"""Emit independently kernel-checked levels of the population-bounded GE2 tree."""

import argparse
import json
from pathlib import Path

from sparse_audit import evolve, step


def survivors(cap, m, parent):
    low, state, black = parent
    for digit in range(4):
        seed = low + (digit << (2 * m))
        if seed.bit_count() > cap:
            continue
        row = seed
        for _ in range(2 * m):
            row = evolve(row)
        even, odd = bool(row & 1), bool(evolve(row) & 1)
        if not odd or (not m and even) or (m and not (black or even)):
            continue
        mid = step(state, not even) if m else 10
        end = step(mid, False) if mid is not None else None
        if end is not None:
            yield seed, end, even


def literal(rows):
    return "[" + ",".join(str(row[0]) for row in rows) + "]"


def combine(names):
    if len(names) == 1:
        return names[0]
    split = len(names) // 2
    return f"(W51.SponsorSparseChunks.glue {combine(names[:split])} {combine(names[split:])})"


def generate(cap, block_size, output):
    parent = [(0, 10, False)]
    manifest = []
    depth = 0
    while parent:
        level = depth + 1
        name = f"W51Sparse{cap}Layer{level:02d}"
        previous = f"W51Sparse{cap}Layer{depth:02d}"
        modules = ["W51SponsorSparseChunks"] if not depth else [previous]
        prelude = [f"import {module}" for module in modules]
        prelude += ["", f"namespace W51.SparseBlocks{cap}", "",
                    "set_option maxRecDepth 16384", "set_option maxHeartbeats 0", ""]
        children = []
        checks = []
        for start in range(0, len(parent), block_size):
            group = parent[start:start + block_size]
            descendants = [child for row in group for child in survivors(cap, depth, row)]
            check = f"b{level}_{len(checks)}"
            prelude += [f"private theorem {check} : W51.SponsorSparseChunks.children {cap} {depth}",
                        f"    {literal(group)}={literal(descendants)} := by decide +kernel", ""]
            checks.append(check)
            children.extend(descendants)
        old = "rfl" if depth == 0 else f"level{depth}"
        prelude += [f"theorem level{level} : W51.SponsorSparseFast.frontier {cap} {level}={literal(children)} :=",
                    f"  W51.SponsorSparseChunks.advance {cap} {depth} {old} {combine(checks)}", "",
                    f"#print axioms level{level}", f"end W51.SparseBlocks{cap}", ""]
        (output / (name + ".lean")).write_text("\n".join(prelude))
        manifest.append({"module": name, "depth": level, "parents": len(parent),
                         "children": len(children), "proof_blocks": len(checks)})
        parent = children
        depth = level
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("population", type=int)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--block", type=int, default=8)
    args = parser.parse_args()
    if args.block < 1 or args.population < 0:
        parser.error("block must be positive and population nonnegative")
    args.dest.mkdir(parents=True, exist_ok=True)
    print(json.dumps(generate(args.population, args.block, args.dest), indent=2))
