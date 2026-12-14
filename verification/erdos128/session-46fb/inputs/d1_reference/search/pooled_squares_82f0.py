"""Reuse unconditional integer squares from an exact conditional certificate.

Session sess-20261211-2255-82f0. A square is nonnegative on every real vector,
so its normal may be reused in a different cell without importing that
certificate's branch assumptions. Only saved, explicit target cell paths are
assumed. Any newly reconstructed certificate must pass both exact checkers.
Original search/certificate engine credit: W9061604 and collaborators.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import reduce
from math import gcd
import argparse
import hashlib
import json
import os
import sys
import time
import warnings

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--pool", required=True, type=Path)
parser.add_argument("--pool-sha256", required=True)
parser.add_argument("--records", required=True, nargs="+", type=Path)
parser.add_argument("--output", required=True, type=Path)
opts = parser.parse_args()
HERE = Path(__file__).resolve().parent
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"
sys.argv = [__file__, "--mask", "24574", "--heavy", "1,2,3,4,5,6,7,9",
            "--alpha", "2/5", "--output", str(opts.output)]
import recursive_sos as s
from scipy.optimize import OptimizeWarning

r, c, np = s.r, s.c, s.np
original_linprog = c.linprog


def one_thread_linprog(*args, **kwargs):
    options = dict(kwargs.pop("options", {}) or {})
    options["threads"] = 1
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
        return original_linprog(*args, options=options, **kwargs)


c.linprog = one_thread_linprog
pool_raw = opts.pool.read_bytes()
assert hashlib.sha256(pool_raw).hexdigest() == opts.pool_sha256
pool_packet = json.loads(pool_raw)
normals = set()


def collect(node):
    if node[0] == "b":
        collect(node[3]); collect(node[4])
        return
    assert node[0] in ("r", "q")
    if node[0] == "q":
        for normal, weight in node[1][2]:
            assert len(normal) == 13 and all(type(x) is int for x in normal)
            if F(weight) == 0:
                continue
            d = reduce(gcd, map(abs, normal), 0)
            if not d:
                continue
            normal = tuple(x // d for x in normal)
            if next(x for x in normal if x) < 0:
                normal = tuple(-x for x in normal)
            normals.add(normal)


collect(pool_packet.get("subtree", pool_packet.get("tree")))
squares = sorted(normals)
assert squares
square_rows = np.asarray([s.product(a, a) for a in squares], dtype=float)
ii, jj = np.triu_indices(c.n)
sys.path.insert(0, str(HERE / "conditional-right-82f0"))
from check_conditional_right import load_checkers, totals
checkers, bindings = load_checkers()
report = {"kind": "TARGETED_UNCONDITIONAL_SQUARE_POOL_EXPERIMENT",
          "session_id": "sess-20261211-2255-82f0", "alpha": "2/5", "mask": 24574,
          "pool_sha256": opts.pool_sha256, "unique_integer_squares": len(squares),
          "pool_assumptions_imported": False, "full_domain_proved": False,
          "lean_acceptance": False, "verifier_bindings": bindings,
          "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), "cells": []}
opts.output.parent.mkdir(parents=True, exist_ok=True)

for path in opts.records:
    raw = path.read_bytes()
    record = json.loads(raw)
    assert record["alpha"] == "2/5" and record.get("moment")
    e = c.Engine(F(2, 5))
    for normal, rhs in record["path"]:
        assert len(normal) == 13 and all(type(x) is int for x in normal)
        e.add(np.asarray(normal, dtype=int), F(rhs))
    eye = np.eye(c.n, dtype=int)
    xs = np.asarray([e.opt(sign * row)[1] for sign in (1, -1) for row in eye])
    started = time.perf_counter()
    base = s.base_rlt(e, xs)
    assert base is not None
    initial, candidates, ids, _ = base
    facets = np.vstack((eye, np.asarray([np.asarray(a, dtype=float) - float(b) for a, b in e.bounds])))
    products = np.asarray([s.product(facets[i], facets[j]) for i, j in ids])
    rows = np.vstack((products, square_rows))
    halves = np.asarray([q for _, _, q in candidates])
    model = np.vstack((np.c_[-rows, np.zeros(len(rows))], np.c_[-halves, np.ones(len(halves))]))
    res = c.linprog(np.r_[np.zeros(len(ii)), -1], A_ub=c.csr_matrix(model),
                    b_ub=np.zeros(len(model)), A_eq=[np.r_[s.product([1]*c.n, [1]*c.n), 0]],
                    b_eq=[1], bounds=[(0, None)]*len(ii)+[(None, None)], method="highs")
    assert res.success, res.message
    project = (-res.fun, candidates, ids, res, squares)
    item = {"record": str(path), "record_sha256": hashlib.sha256(raw).hexdigest(),
            "signed_path": record["path"], "recorded_bound": record["bound"],
            "rlt_initial_bound": initial, "pooled_bound": project[0],
            "seconds": time.perf_counter() - started, "status": "no_exact_candidate"}
    if project[0] < .040000003:
        certificate = s.exact_sos(e, project)
        if certificate is not None:
            packet = {"alpha": "2/5", "orientation": [], "tree": ["q", certificate]}
            vector = checkers["vector"](packet, record["path"])
            matrix = checkers["matrix"](packet, record["path"])
            item.update(status="both_conditional_fraction_checks_passed", tree=packet["tree"],
                        totals=totals(vector, matrix))
    report["cells"].append(item)
    opts.output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: v for k, v in item.items() if k not in ("signed_path", "tree")}), flush=True)
print(json.dumps({"report": str(opts.output), "sha256": hashlib.sha256(opts.output.read_bytes()).hexdigest(),
                  "unique_integer_squares": len(squares)}), flush=True)
