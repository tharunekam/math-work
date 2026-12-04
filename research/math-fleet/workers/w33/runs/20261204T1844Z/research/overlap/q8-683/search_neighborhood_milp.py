#!/usr/bin/env python3
"""Bounded numerical MILP feasibility probes; no timeout is an upper bound."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import platform
import time

import numpy as np
import scipy
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_array

HERE = Path(__file__).parent
parser = argparse.ArgumentParser()
parser.add_argument("--facet-bounds", action="store_true")
args = parser.parse_args()
prefix = "facet-milp" if args.facet_bounds else "milp"
N = 8
edges = [(x, x | (1 << i)) for x in range(256) for i in range(8) if not x & (1 << i)]
ids = {e: i for i, e in enumerate(edges)}
source = json.loads((HERE / "reference-q8-682.json").read_text())
seed = {tuple(e) for e in source["edges"]}
seed_ids = [ids[e] for e in seed]
faces = []
for i, j in itertools.combinations(range(8), 2):
    for x in range(256):
        if x & ((1 << i) | (1 << j)):
            continue
        y, z, w = x | (1 << i), x | (1 << j), x | (1 << i) | (1 << j)
        faces.append([ids[e] for e in [(x, y), (x, z), (y, w), (z, w)]])
assert len(edges) == 1024 and len(faces) == 1792
rows, cols = [], []
for r, f in enumerate(faces):
    rows.extend([r] * 4)
    cols.extend(f)
rows.extend([1792] * 1024)
cols.extend(range(1024))
rows.extend([1793] * len(seed_ids))
cols.extend(seed_ids)
lower = [-np.inf] * 1792 + [683, 0.0]
upper = [3.0] * 1792 + [683, np.inf]
if args.facet_bounds:
    # Imported published finite bounds ex(Q7,C4)<=304 and ex(Q6,C4)<=132.
    # No lower-dimensional bound is assumed.
    for k in (1, 2):
        for fixed in itertools.combinations(range(8), k):
            for values in itertools.product((0, 1), repeat=k):
                included = [i for i, (x, y) in enumerate(edges)
                            if all(((x >> d) & 1) == b == ((y >> d) & 1)
                                   for d, b in zip(fixed, values))]
                r = len(lower)
                rows.extend([r] * len(included))
                cols.extend(included)
                lower.append(-np.inf)
                upper.append(304 if k == 1 else 132)
    for direction in range(8):
        included = [i for i, (x, y) in enumerate(edges) if x ^ y == 1 << direction]
        rows.extend([len(lower)] * len(included))
        cols.extend(included)
        lower.append(75)
        upper.append(np.inf)
A = csc_array((np.ones(len(rows)), (np.array(rows, dtype=np.int32), np.array(cols, dtype=np.int32))), shape=(len(lower), 1024))
lower, upper = np.array(lower), np.array(upper)
receipt = {
    "method": "0/1 MILP: all 1792 face sums <=3; total edges=683; at most r deletions from immutable 682 seed",
    "python": platform.python_version(), "scipy": scipy.__version__,
    "seed_sha256": hashlib.sha256((HERE / "reference-q8-682.json").read_bytes()).hexdigest(),
    "variables": 1024, "face_constraints": 1792, "target_edges": 683,
    "facet_bounds": {"Q7": 304, "Q6": 132, "direction_minimum": 75} if args.facet_bounds else None,
    "total_constraints": len(lower),
    "probes": [],
    "scope": "Numerical bounded-neighborhood searches. Solver status2 is its infeasibility report for that stated neighborhood; no independently checkable unsatisfiability certificate is produced. Timeouts have no mathematical upper-bound implication."
}
probes = [(4, 60), (8, 90), (682, 120)] if args.facet_bounds else [(1, 15), (2, 20), (3, 30), (4, 45), (6, 60), (8, 60), (12, 60)]
for radius, budget in probes:
    lower[1793] = 682 - radius
    start = time.monotonic()
    res = milp(np.zeros(1024), integrality=np.ones(1024), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A, lower, upper),
               options={"time_limit": budget, "mip_rel_gap": 0.0, "presolve": True})
    item = {"maximum_removed_seed_edges": radius, "maximum_symmetric_difference": 2 * radius + 1,
            "time_limit_seconds": budget, "elapsed_seconds": time.monotonic() - start,
            "status": int(res.status), "message": res.message,
            "mip_node_count": int(res.mip_node_count) if getattr(res, "mip_node_count", None) is not None else None,
            "has_candidate": res.x is not None}
    if res.x is not None:
        chosen = [edges[i] for i, x in enumerate(res.x) if x > 0.5]
        item["rounded_edges"] = len(chosen)
        item["largest_integrality_error"] = float(np.max(np.abs(res.x - np.round(res.x))))
        candidate = {"n": 8, "num_edges": len(chosen), "edges": chosen,
                     "scope": "Unverified MILP candidate; run the independent checker before any witness claim."}
        (HERE / f"{prefix}-candidate.json").write_text(json.dumps(candidate) + "\n")
    receipt["probes"].append(item)
    (HERE / f"{prefix}-search-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(item), flush=True)
    if res.x is not None:
        break
