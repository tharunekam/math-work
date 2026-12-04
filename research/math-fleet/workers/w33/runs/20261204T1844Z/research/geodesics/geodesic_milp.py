"""Search square-free directed cube graphs, with independent integer witness checks.

The HiGHS optimality flag is computational evidence, not a Lean certificate.
The objective counts surviving antipodal increasing-coordinate geodesics.
"""
import argparse
import itertools
import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def instance(n):
    edges = [(s, i) for s in range(1 << n) for i in range(n) if not (s >> i) & 1]
    index = {e: j for j, e in enumerate(edges)}
    squares = []
    for s in range(1 << n):
        absent = [i for i in range(n) if not (s >> i) & 1]
        for i, j in itertools.combinations(absent, 2):
            squares.append([index[s, i], index[s, j], index[s | (1 << i), j], index[s | (1 << j), i]])
    paths = []
    for order in itertools.permutations(range(n)):
        s = 0
        path = []
        for i in order:
            path.append(index[s, i])
            s |= 1 << i
        paths.append(path)
    return edges, squares, paths


def validate(n, edges, present):
    chosen = {edges[i] for i in present}
    faces = 0
    for s in range(1 << n):
        for i, j in itertools.combinations([i for i in range(n) if not (s >> i) & 1], 2):
            if {(s, i), (s, j), (s | (1 << i), j), (s | (1 << j), i)} <= chosen:
                faces += 1
    counts = [0] * (1 << n)
    counts[0] = 1
    for s in range(1 << n):
        for i in range(n):
            if (s, i) in chosen:
                counts[s | (1 << i)] += counts[s]
    perm_count = 0
    for order in itertools.permutations(range(n)):
        s = 0
        for i in order:
            if (s, i) not in chosen:
                break
            s |= 1 << i
        else:
            perm_count += 1
    assert perm_count == counts[-1]
    assert faces == 0
    return {"paths": perm_count, "edges": len(chosen), "squares": faces,
            "path_count_by_vertex": counts,
            "chosen_edges": [[s, i] for s, i in sorted(chosen)]}


def solve(n, seconds):
    edges, squares, paths = instance(n)
    ne, npth = len(edges), len(paths)
    rr, cc, vv, hi = [], [], [], []
    row = 0
    for sq in squares:
        for e in sq:
            rr.append(row); cc.append(e); vv.append(1.)
        hi.append(3.); row += 1
    for p, path in enumerate(paths):
        for e in path:
            rr.extend([row, row]); cc.extend([ne + p, e]); vv.extend([1., -1.])
            hi.append(0.); row += 1
    matrix = coo_matrix((vv, (rr, cc)), shape=(row, ne + npth)).tocsc()
    lb = np.zeros(ne + npth)
    # Every nonempty optimal solution has a geodesic. Relabel axes to fix this one.
    for e in paths[0]:
        lb[e] = 1.
    objective = np.concatenate([np.zeros(ne), -np.ones(npth)])
    integrality = np.concatenate([np.ones(ne), np.zeros(npth)])
    started = time.time()
    result = milp(objective, integrality=integrality,
                  bounds=Bounds(lb, np.ones(ne + npth)),
                  constraints=LinearConstraint(matrix, -np.inf, hi),
                  options={"time_limit": seconds, "mip_rel_gap": 0.0, "presolve": True})
    output = {"n": n, "seconds": time.time() - started,
              "status": int(result.status), "message": result.message,
              "mip_upper_bound": -float(result.mip_dual_bound) if result.mip_dual_bound is not None else None,
              "mip_gap": float(result.mip_gap) if result.mip_gap is not None else None,
              "formal_verification": False}
    if result.x is not None:
        output["witness"] = validate(n, edges, [i for i, x in enumerate(result.x[:ne]) if x > .5])
        output["normalized_paths"] = output["witness"]["paths"] / math.factorial(n)
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("--seconds", type=float, default=45)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = solve(args.n, args.seconds)
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    print(encoded)
