"""Minimize a weighted cover of all possible pairs of original and reflected branch cells."""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tree", type=Path)
    p.add_argument("manifest", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    nodes = json.loads(args.tree.read_bytes())["nodes"]
    manifest = json.loads(args.manifest.read_bytes())
    cases = {case["node"]: case for case in manifest["cases"]}
    names = sorted(cases)
    triples = list(combinations(range(16), 3))
    reversal = {n: 1+triples.index(tuple(15-x for x in reversed(t))) for n,t in enumerate(triples, 1)}
    assert all(reversal[reversal[i]] == i for i in reversal)
    def flip(v):
        return (1 if v > 0 else -1) * reversal[abs(v)]
    cubes = [set(nodes[n]["units"]) for n in names]
    opposites = [{-flip(v) for v in c} for c in cubes]
    edges = [(i,j) for i in range(len(cubes)) for j in range(i,len(cubes)) if cubes[i].isdisjoint(opposites[j])]
    matrix = lil_matrix((len(edges), len(names)))
    for k,(i,j) in enumerate(edges):
        matrix[k,i] = matrix[k,j] = 1
    objective = np.array([cases[n]["shared_core_clauses"] * (1+cases[n]["verification"]["branches"]) for n in names])
    res = milp(objective, integrality=np.ones(len(names)), bounds=Bounds(0, 1),
               constraints=LinearConstraint(matrix.tocsr(), 1, np.inf), options={"mip_rel_gap":0.0})
    if not res.success: raise ValueError(res.message)
    keep = [i for i,xi in enumerate(res.x) if xi > 0.5]
    assert all(i in keep or j in keep for i,j in edges)
    kept = [names[i] for i in keep]
    removed = sorted(set(names)-set(kept))
    key = lambda node,field: cases[node][field]
    branches = lambda nodes: sum(cases[n]["verification"]["branches"] for n in nodes)
    summary = {"method":"Minimum-weight vertex cover. A compatible pair consists of a leaf of the original tree and a leaf of its reversed coloring. At least one leaf in every unordered pair is retained.",
        "weight":"product of the paired-core clause count and its number of terminal rows",
        "tree_sha256":sha256(args.tree.read_bytes()).hexdigest(), "clustered_manifest_sha256":sha256(args.manifest.read_bytes()).hexdigest(),
        "compatible_pairs":len(edges), "self_pairs":sum(i==j for i,j in edges),
        "input_leaves":len(names), "selected_leaves":len(kept), "omitted_leaves":len(removed),
        "original_weight":int(sum(objective)), "selected_weight":int(sum(objective[i] for i in keep)),
        "mip_relative_gap":float(res.mip_gap), "original_decisions":branches(names),"selected_decisions":branches(kept),
        "kept":kept, "omitted":removed}
    args.output.write_text(json.dumps(summary,indent=2)+"\n")
    print({k:v for k,v in summary.items() if k not in ("kept","omitted")})
if __name__ == "__main__":main()
