"""Targeted square-separation experiment; never a full-domain proof.

Session sess-20261211-2255-82f0. Keep the original search untouched and
revisit explicit saved conditional cells with richer integer eigenvectors.
Any reconstructed certificate must pass both pinned rational checkers under
the complete recorded signed path. Original engine credit: W9061604 et al.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import reduce
from math import gcd
import argparse
import hashlib
import inspect
import json
import os
import sys
import time
import warnings

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--records", nargs="+", type=Path, required=True)
parser.add_argument("--output", type=Path, required=True)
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
assert c.args.alpha == F(2, 5) and not c.args.order
assert c.engine["V"] == list(range(1, 13)) + [14]
assert len(c.engine["M"]) == 20 and int(c.A.sum()) == 56


def richer_negative_cuts(Y):
    vals, vecs = np.linalg.eigh(Y)
    out = {}
    for val, v in zip(vals, vecs.T):
        if val >= -1e-9:
            continue
        for scale in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128):
            row = np.rint(scale * v / np.max(np.abs(v))).astype(int)
            d = reduce(gcd, map(int, abs(row)), 0)
            if not d:
                continue
            row //= d
            if row[np.flatnonzero(row)[0]] < 0:
                row = -row
            score = -float(row @ Y @ row) / float(row @ row)
            if score > 1e-9:
                out[tuple(map(int, row))] = score
    return [(np.asarray(k, dtype=int), F(0)) for k, _ in
            sorted(out.items(), key=lambda kv: (-kv[1], max(abs(x) for x in kv[0])))[:24]]


# The two experimental differences are documented and emitted in the report:
# richer integer scales and a higher bounded separation-round count.
code = inspect.getsource(s.sos_rlt)
assert code.count("range(24)") == 1
code = code.replace("range(24)", "range(64)")
namespace = dict(vars(s))
exec(compile(code, "<richer-square-separation>", "exec"), namespace)
rich_sos_rlt = namespace["sos_rlt"]
sys.path.insert(0, str(HERE / "conditional-right-82f0"))
from check_conditional_right import load_checkers, totals
checkers, bindings = load_checkers()
report = {
    "kind": "TARGETED_CONDITIONAL_SQUARE_PRECISION_EXPERIMENT",
    "session_id": "sess-20261211-2255-82f0",
    "alpha": "2/5", "mask": 24574, "heavy": [1, 2, 3, 4, 5, 6, 7, 9],
    "orientation": [], "full_domain_proved": False, "lean_acceptance": False,
    "integer_scales": [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128],
    "separation_round_limit": 64,
    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "derived_sos_function_sha256": hashlib.sha256(code.encode()).hexdigest(),
    "verifier_bindings": bindings, "cells": [],
}
opts.output.parent.mkdir(parents=True, exist_ok=True)
for path in opts.records:
    raw = path.read_bytes()
    record = json.loads(raw)
    assert record["alpha"] == "2/5" and record.get("moment")
    assert all(len(a) == 13 and all(type(v) is int for v in a) for a, _ in record["path"])
    e = c.Engine(F(2, 5))
    for normal, rhs in record["path"]:
        e.add(np.asarray(normal, dtype=int), F(rhs))
    eye = np.eye(c.n, dtype=int)
    xs = np.asarray([e.opt(sign * row)[1] for sign in (1, -1) for row in eye])
    start = time.perf_counter()
    r.negative_cuts = richer_negative_cuts
    project = rich_sos_rlt(e, xs)
    result = {"record": str(path), "record_sha256": hashlib.sha256(raw).hexdigest(),
              "signed_path": record["path"], "recorded_original_bound": record["bound"],
              "richer_bound": None if project is None else project[0],
              "squares": None if project is None else len(project[4]),
              "elapsed_seconds": time.perf_counter() - start,
              "status": "no_exact_candidate"}
    if project is not None and project[0] < .040000003:
        certificate = s.exact_sos(e, project)
        if certificate is not None:
            packet = {"alpha": "2/5", "orientation": [], "tree": ["q", certificate]}
            vector = checkers["vector"](packet, record["path"])
            matrix = checkers["matrix"](packet, record["path"])
            result.update(status="both_conditional_fraction_checks_passed",
                          totals=totals(vector, matrix), tree=packet["tree"])
    report["cells"].append(result)
    opts.output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("signed_path", "tree")}), flush=True)
print(json.dumps({"report": str(opts.output), "sha256": hashlib.sha256(opts.output.read_bytes()).hexdigest()}), flush=True)
