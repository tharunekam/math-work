"""Search for a simpler exact certificate on one already proved leaf.

Session sess-20261211-2255-82f0. New idea: admit all original facet-product
columns and all globally feasible halves, then seek integer weights on a
small fixed grid. The saved integer squares remain unconditional. Numerical
MILP status is not acceptance; reconstruct, validate capacities exactly, and
run both pinned rational checkers under the identical complete signed path.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import argparse
import hashlib
import json
import os
import sys
import time
import warnings

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--packet", required=True, type=Path)
cli.add_argument("--packet-sha256", required=True)
cli.add_argument("--leaf-index", required=True, type=int)
cli.add_argument("--denominator", required=True, type=int)
cli.add_argument("--seconds", required=True, type=float)
cli.add_argument("--output", required=True, type=Path)
opts = cli.parse_args()
assert 0 < opts.denominator <= 1000000000 and 0 < opts.seconds <= 120
HERE = Path(__file__).resolve().parent
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"
sys.argv = [__file__, "--mask", "24574", "--heavy", "1,2,3,4,5,6,7,9",
            "--alpha", "2/5", "--output", str(opts.output)]
import recursive_sos as s
from scipy.optimize import milp, Bounds, LinearConstraint, OptimizeWarning
c, np = s.c, s.np
original_linprog = c.linprog


def one_thread_linprog(*args, **kwargs):
    options = dict(kwargs.pop("options", {}) or {})
    options["threads"] = 1
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
        return original_linprog(*args, options=options, **kwargs)


c.linprog = one_thread_linprog
raw = opts.packet.read_bytes()
assert hashlib.sha256(raw).hexdigest() == opts.packet_sha256
packet = json.loads(raw)
assert packet["alpha"] == "2/5" and packet["orientation"] == []
leaves = []


def walk(node, path):
    if node[0] == "b":
        _, a, b, left, right = node
        walk(left, path + [[a, str(F(b))]])
        walk(right, path + [[[-x for x in a], str(-F(b))]])
    else:
        assert node[0] in ("r", "q")
        leaves.append((node, path))


walk(packet["tree"], [])
node, path = leaves[opts.leaf_index]
e = c.Engine(F(2, 5))
for a, b in path:
    e.add(np.asarray(a, dtype=int), F(b))
eye = np.eye(c.n, dtype=int)
xs = np.asarray([e.opt(sign * row)[1] for sign in (1, -1) for row in eye])
project = s.base_rlt(e, xs)
assert project is not None
_, halves, ids, _ = project
norms = [[F(int(x)) for x in row] for row in eye] + [
    [F(int(x)) - F(b) for x in a] for a, b in e.bounds]
squares = [a for a, weight in node[1][2] if F(weight) > 0] if node[0] == "q" else []
columns = [s.product(norms[int(i)], norms[int(j)]) for i, j in ids]
columns += [[F(x) for x in s.product(a, a)] for a in squares]
columns += [[F(float(x)) for x in energy] for _, _, energy in halves]
target = [F(1 if i == j else 2, 25) for i in range(c.n) for j in range(i, c.n)]
scale = 1
for row in columns + [target]:
    for q in row:
        scale = lcm(scale, q.denominator)
assert scale <= 10000, "All current facet/energy coefficients have small exact denominators"
integer_columns = [[int(x * scale) for x in row] for row in columns]
integer_target = [int(x * scale) * opts.denominator for x in target]
hstart = len(ids) + len(squares)
mass_row = [0] * hstart + [1] * len(halves)
matrix = np.asarray(integer_columns, dtype=float).T
matrix = np.vstack((matrix, mass_row))
upper = np.asarray(integer_target + [opts.denominator], dtype=float)
lower = np.r_[np.full(len(target), -np.inf), opts.denominator]
start = time.perf_counter()
with warnings.catch_warnings():
    warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*")
    result = milp(np.zeros(len(columns)), integrality=np.ones(len(columns)),
                  bounds=Bounds(np.zeros(len(columns)), np.full(len(columns), np.inf)),
                  constraints=LinearConstraint(c.csr_matrix(matrix), lower, upper),
                  options={"time_limit": opts.seconds, "node_limit": 20000, "threads": 1})
report = {"kind": "FIXED_GRID_INTEGER_CERTIFICATE_SEARCH", "session_id": "sess-20261211-2255-82f0",
          "input_packet_sha256": opts.packet_sha256, "leaf_index": opts.leaf_index,
          "signed_path": path, "denominator": opts.denominator, "coefficient_scale": scale,
          "product_columns": len(ids), "square_columns": len(squares), "half_columns": len(halves),
          "solver_status": int(result.status), "solver_message": result.message,
          "solver_seconds": time.perf_counter() - start, "exact_status": "no_accepted_candidate",
          "full_domain_proved": False, "lean_acceptance": False,
          "original_leaf_bytes": len(json.dumps(node, separators=(",", ":")).encode()),
          "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if result.x is not None:
    values = [int(round(float(x))) for x in result.x]
    integer_residuals = [t - sum(v * col[k] for v, col in zip(values, integer_columns))
                         for k, t in enumerate(integer_target)]
    exact_valid = (all(v >= 0 for v in values) and sum(values[hstart:]) == opts.denominator
                   and all(x >= 0 for x in integer_residuals))
    report.update(integer_coefficients_valid=exact_valid,
                  maximum_integrality_error=float(max(abs(float(x) - v) for x, v in zip(result.x, values))))
    if exact_valid:
        products = [[int(i), int(j), str(F(v, opts.denominator))]
                    for (i, j), v in zip(ids, values[:len(ids)]) if v]
        square_terms = [[a, str(F(v, opts.denominator))]
                        for a, v in zip(squares, values[len(ids):hstart]) if v]
        selected = []
        caps_ok = True
        for (mask, pivot, _), v in zip(halves, values[hstart:]):
            if not v:
                continue
            low, ld = c.safe_lower_bound(e, -c.B[mask])
            high, hd = c.safe_lower_bound(e, c.B[mask] + eye[pivot])
            caps_ok = caps_ok and low >= -F(1, 2) and high >= F(1, 2)
            selected.append([mask, pivot, str(F(v, opts.denominator)), ld, hd])
        report["exact_capacities_valid"] = caps_ok
        if caps_ok:
            candidate = {"alpha": "2/5", "orientation": [], "tree": ["q", [products, selected, square_terms]]}
            sys.path.insert(0, str(HERE / "conditional-right-82f0"))
            from check_conditional_right import load_checkers, totals
            checkers, bindings = load_checkers()
            vector = checkers["vector"](candidate, path)
            matrix_report = checkers["matrix"](candidate, path)
            report.update(exact_status="both_conditional_fraction_checks_passed", candidate=candidate["tree"],
                          candidate_leaf_bytes=len(json.dumps(candidate["tree"], separators=(",", ":")).encode()),
                          totals=totals(vector, matrix_report), verifier_bindings=bindings)
opts.output.parent.mkdir(parents=True, exist_ok=True)
opts.output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k not in ("candidate", "signed_path", "verifier_bindings")}), flush=True)
