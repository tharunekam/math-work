"""Emit Lean frontier checkpoints. The kernel recomputes the tree and each survivor."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("certificate", type=Path)
parser.add_argument("--size", type=int, default=128)
parser.add_argument("--limit", type=int)
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
data = json.loads(args.certificate.read_text())
tree = data["tree"]
small = data["a_max"] == 16
window = "smallWindow" if small else "largeWindow"
prefix = "small" if small else "large"


@dataclass
class Region:
    start: int
    count: int
    depth: int
    seams: list


path = {0: ()}
regions = {}
order = []


def seal(region):
    regions[region.start] = region
    order.append(region.start)
    return Region(region.start, 0, 0, [region.start])


def visit(i):
    cutoff, children = tree[i]
    pieces = []
    for q, k in children:
        path[k] = path[i] + (q,)
        pieces.append(visit(k))
    while 1 + sum(p.count for p in pieces) > args.size:
        idx = max(range(len(pieces)), key=lambda j: pieces[j].count)
        pieces[idx] = seal(pieces[idx])
    return Region(i, 1 + sum(p.count for p in pieces),
                  (1 + max((p.depth for p in pieces), default=0)) if cutoff else 0,
                  [j for p in pieces for j in p.seams])


seal(visit(0))
starts = {path[k]: k for k in regions}
chunk = (lambda i: f"{prefix}State{i}")
win = window
which = "W115Phantom"
defs = []
blocks = []
for i in sorted(regions):
    if i == 0:
        defs.append(f"def {chunk(i)} : SearchState := rootState")
    else:
        par = path[i][:-1]
        while par not in starts:
            par = par[:-1]
        additions = ",".join(str(x) for x in path[i][len(par):])
        defs.append(f"def {chunk(i)} : SearchState := [{additions}].foldl childState {chunk(starts[par])}")
for i in order[:args.limit]:
    g = regions[i]
    boundary = "[" + ",".join(chunk(j) for j in g.seams) + "]"
    sealed = "frontier_nil"
    for j in reversed(g.seams):
        sealed = f"(frontier_cons ({prefix}Impossible{j} m) {sealed})"
    block = f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem {prefix}Pass{i} : traverse {win} Phantom65537.h2DivisorCandidates {boundary} {g.depth} {chunk(i)} = true := by
  decide +kernel

theorem {prefix}Impossible{i} {{I}} (m : Model {win} I) : ¬ StateHolds I {chunk(i)} :=
  traverse_sound m Phantom65537.h2DivisorCandidates {sealed} _ _ {prefix}Pass{i}"""
    blocks.append(block)
body = f"import Traversal\nimport WindowDefs\nimport WitnessTable\n\nnamespace {which}\n\n" + "\n".join(defs) + "\n\n" + "\n\n".join(blocks) + "\n\nend " + which + "\n"
if args.limit is None:
    body += f"#print axioms {which}.{prefix}Impossible0\n"
args.out.write_text(body)
print(f"{len(tree)} prefixes, {len(regions)} regions, {len(body.encode())} bytes,"
      f" maximum frontier {max(len(r.seams) for r in regions.values())}, maximum local depth {max(r.depth for r in regions.values())}")
