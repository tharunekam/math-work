"""Replace leaf weights by unique exact LP vertices on the same proof scope.

Session sess-20261211-2255-82f0. Each leaf retains only columns from its
original independently checked certificate. Capacity duals of retained halves
are unchanged. A numerical basic solution is merely a discovery aid: its
active face must have full rational rank, its uniquely reconstructed weights
must be nonnegative, the half mixture must have mass one, and every exact
coefficient residual must be nonnegative. Both independent full-domain
checkers remain required after assembling the alternative packet.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from functools import lru_cache
from copy import deepcopy
import argparse
import gzip
import hashlib
import json
import os
import time
import warnings

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
import sympy as sp
import compress_common_grid as C

PACKET_SHA = "41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943"


def canonical(value):
    return json.dumps(value, separators=(",", ":")).encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packet", required=True, type=Path)
    cli.add_argument("--output", required=True, type=Path)
    cli.add_argument("--report", required=True, type=Path)
    cli.add_argument("--limit", type=int)
    opts = cli.parse_args()
    started = time.perf_counter()
    raw = opts.packet.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PACKET_SHA
    original = json.loads(raw)
    assert original["alpha"] == "2/5" and original["orientation"] == []
    packet = deepcopy(original)
    G = C.G
    rows = [(tuple(-x for x in G.bits(mask)), -F(2, 5)) for mask in G.MAXIMAL]
    rows.append((tuple(int(v in G.HEAVY) for v in G.LABELS), F(1, 2)))
    energy = lru_cache(None)(C.energy)
    target = tuple(q / 25 for q in C.product(G.ONE, G.ONE))
    reports = []

    def leaf(node, path):
        index = len(reports)
        tick = time.perf_counter()
        terms, halves, squares = node[1]
        normals = G.EYE + tuple(tuple(F(x) - b for x in a) for a, b in rows)
        columns = [C.product(normals[i], normals[j]) for i, j, _ in terms]
        columns += [C.product(tuple(map(F, normal)), tuple(map(F, normal))) for normal, _ in squares]
        columns += [energy(h[0], h[1]) for h in halves]
        hstart = len(terms) + len(squares)
        scale = lcm(*(x.denominator for col in columns + [target] for x in col))
        integer_columns = [[int(x * scale) for x in col] for col in columns]
        integer_target = [int(x * scale) for x in target]
        a = np.asarray(integer_columns, dtype=float).T
        mass = np.asarray([[int(i >= hstart) for i in range(len(columns))]], dtype=float)
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
            lp = linprog(np.ones(len(columns)), A_ub=a, b_ub=integer_target,
                         A_eq=mass, b_eq=[1], bounds=(0, None), method="highs",
                         options={"threads": 1, "time_limit": 10,
                                  "primal_feasibility_tolerance": 1e-9,
                                  "dual_feasibility_tolerance": 1e-9})
        report = {"leaf_index": index, "original_leaf_sha256": hashlib.sha256(canonical(node)).hexdigest(),
                  "signed_path_sha256": hashlib.sha256(canonical(path)).hexdigest(),
                  "solver_success": bool(lp.success), "solver_status": int(lp.status),
                  "solver_message": lp.message, "original_variables": len(columns),
                  "status": "original_leaf_retained", "coefficient_scale": scale,
                  "capacity_duals_changed": False, "new_columns_added": False}
        accepted = None
        attempts = []
        if lp.success:
            residual = np.asarray(integer_target) - a @ lp.x
            for active_tol, zero_tol in ((1e-9, 2e-7), (1e-11, 2e-8), (1e-13, 2e-9)):
                active = [j for j, q in enumerate(lp.x) if q > active_tol]
                zero = [k for k, q in enumerate(residual) if abs(q) < zero_tol]
                equations = [[integer_columns[j][k] for j in active] + [integer_target[k]] for k in zero]
                equations.append([int(j >= hstart) for j in active] + [1])
                reduced, pivots = sp.Matrix(equations).rref()
                attempt = {"active_tolerance": active_tol, "zero_tolerance": zero_tol,
                           "active_variables": len(active), "zero_equations": len(zero),
                           "rank": len(pivots), "consistent": len(active) not in pivots}
                attempts.append(attempt)
                if len(active) in pivots or len(pivots) != len(active):
                    continue
                values = [F(reduced[j, -1]) for j in range(len(active))]
                rs = [t - sum(v * integer_columns[j][k] for j, v in zip(active, values))
                      for k, t in enumerate(integer_target)]
                ok = (all(v >= 0 for v in values)
                      and sum(v for j, v in zip(active, values) if j >= hstart) == 1
                      and all(v >= 0 for v in rs))
                attempt["exact_all_coefficients_valid"] = ok
                if ok:
                    accepted = dict(zip(active, values)), rs
                    break
        report["reconstruction_attempts"] = attempts
        if accepted is not None:
            values, residual = accepted
            new_terms, new_squares, new_halves = [], [], []
            retained_columns, retained_values = [], []
            for j in range(len(columns)):
                v = values.get(j, F(0))
                if not v:
                    continue
                retained_columns.append(integer_columns[j])
                retained_values.append(v)
                if j < len(terms):
                    i0, i1, _ = terms[j]
                    new_terms.append([i0, i1, str(v)])
                elif j < hstart:
                    normal, _ = squares[j - len(terms)]
                    new_squares.append([normal, str(v)])
                else:
                    mask, pivot, _, lo, hi = halves[j - hstart]
                    new_halves.append([mask, pivot, str(v), lo, hi])
            assert new_halves
            new = ["q", [new_terms, new_halves, new_squares]]
            zeros = [k for k, v in enumerate(residual) if v == 0]
            hstart_new = len(new_terms) + len(new_squares)
            equations = [[col[k] for col in retained_columns] + [integer_target[k]] for k in zeros]
            equations.append([int(j >= hstart_new) for j in range(len(retained_values))] + [1])
            reduced, pivots = sp.Matrix(equations).rref()
            assert len(pivots) == len(retained_values) and len(retained_values) not in pivots
            assert [F(reduced[j, -1]) for j in range(len(retained_values))] == retained_values
            node[:] = new
            report.update(status="unique_exact_vertex", candidate_leaf_sha256=hashlib.sha256(canonical(new)).hexdigest(),
                          variables=len(retained_values), rank=len(pivots), free_variables=0,
                          zero_coefficient_bitmask=str(sum(1 << k for k in zeros)),
                          products=len(new_terms), halves=len(new_halves), squares=len(new_squares),
                          denominator_digits=len(str(lcm(*(v.denominator for v in retained_values)))))
        report["elapsed_seconds"] = time.perf_counter() - tick
        reports.append(report)
        if len(reports) % 25 == 0 or report["status"] != "unique_exact_vertex":
            print(json.dumps({"processed": len(reports), "converted": sum(x["status"] == "unique_exact_vertex" for x in reports),
                              "current_leaf_index": index, "current_status": report["status"],
                              "elapsed_seconds": time.perf_counter() - started}), flush=True)

    def visit(node, path):
        if node[0] == "b":
            _, a, b, ge, le = node
            a, b = tuple(a), F(b)
            rows.append((a, b)); visit(ge, path + [[list(a), str(b)]])
            rows[-1] = (tuple(-x for x in a), -b)
            visit(le, path + [[[-x for x in a], str(-b)]])
            rows.pop()
        else:
            assert node[0] == "q"
            if opts.limit is None or len(reports) < opts.limit:
                leaf(node, path)

    visit(packet["tree"], [])
    candidate = canonical(packet)
    opts.output.parent.mkdir(parents=True, exist_ok=True)
    opts.output.write_bytes(candidate)
    compressed = gzip.compress(candidate, compresslevel=9, mtime=0)
    opts.output.with_suffix(opts.output.suffix + ".gz").write_bytes(compressed)
    report = {"kind": "EXACT_VERTEX_REPLACEMENT_FULL_CERTIFICATE_CANDIDATE",
              "session_id": "sess-20261211-2255-82f0", "source_packet_sha256": PACKET_SHA,
              "candidate_packet_sha256": hashlib.sha256(candidate).hexdigest(),
              "candidate_bytes": len(candidate), "candidate_gzip_bytes": len(compressed),
              "candidate_gzip_sha256": hashlib.sha256(compressed).hexdigest(),
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "helper_sources": [{"path": str(Path(m.__file__)), "sha256": hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()}
                                 for m in (C, G)],
              "processed_leaves": len(reports), "converted_leaves": sum(x["status"] == "unique_exact_vertex" for x in reports),
              "fallback_leaves": [x["leaf_index"] for x in reports if x["status"] != "unique_exact_vertex"],
              "branch_tree_and_conditions_unchanged": True,
              "new_columns_added": False, "retained_half_capacity_duals_unchanged": True,
              "full_domain_independent_check": "pending", "lean_acceptance": False,
              "kernel_reconstruction_runtime_tested": False, "leaves": reports,
              "elapsed_seconds": time.perf_counter() - started}
    opts.report.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("leaves", "helper_sources")}), flush=True)


if __name__ == "__main__":
    main()
