"""Seek a smaller exact certificate by maximizing coefficient slack first.

Session sess-20261211-2255-82f0. This is a replacement-leaf experiment on an
already independently checked full certificate. The complete signed path,
graph, independence threshold, and heavy set stay identical. Numerical LP
success is not acceptance: exact rational face reconstruction and both
pinned conditional Fraction checkers must succeed for a candidate result.
The canonical full packet is never rewritten by this program.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse
import ast
import hashlib
import json
import sys
import time

MODEL_SHA = "8d9d796ff18d7feefd47e0a45f7c52c7733b916cc7772298f9a641ac25ae7e01"
SESSION = "sess-20261211-2255-82f0"


def canonical(value):
    return json.dumps(value, separators=(",", ":")).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--packet-sha256", required=True)
    parser.add_argument("--leaf-index", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    opts = parser.parse_args()
    started = time.perf_counter()
    here = Path(__file__).resolve().parent
    model_path = here / "milp_simple_weights_82f0.py"
    model_raw = model_path.read_bytes()
    assert hashlib.sha256(model_raw).hexdigest() == MODEL_SHA

    # Reuse the exact hash-pinned model construction, excluding its entire
    # MILP execution and output stage. This is ordinary local Python tooling.
    syntax = ast.parse(model_raw, filename=str(model_path))
    anchors = [i for i, statement in enumerate(syntax.body)
               if isinstance(statement, ast.Assign)
               and any(isinstance(t, ast.Name) and t.id == "start"
                       for t in statement.targets)]
    assert len(anchors) == 1
    syntax.body = syntax.body[:anchors[0]]
    sys.path.insert(0, str(here))
    sys.argv = [str(model_path), "--packet", str(opts.packet),
                "--packet-sha256", opts.packet_sha256,
                "--leaf-index", str(opts.leaf_index), "--denominator", "1",
                "--seconds", "1", "--output", str(opts.output)]
    model = {"__file__": str(model_path), "__name__": "certificate_model_only"}
    exec(compile(syntax, str(model_path), "exec"), model)
    np, c = model["np"], model["c"]
    matrix = model["matrix"][:-1]
    target = model["upper"][:-1]
    mass = model["matrix"][-1:]
    lp_started = time.perf_counter()
    result = c.linprog(matrix.sum(axis=0), A_ub=matrix, b_ub=target,
                       A_eq=mass, b_eq=[1], bounds=(0, None), method="highs")
    report = {"kind": "EXACT_MAXIMUM_SLACK_FACE_RECONSTRUCTION",
              "session_id": SESSION, "input_packet_sha256": opts.packet_sha256,
              "model_source_sha256": MODEL_SHA, "leaf_index": opts.leaf_index,
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "signed_path": model["path"], "solver_success": bool(result.success),
              "solver_message": result.message,
              "solver_seconds": time.perf_counter() - lp_started,
              "original_leaf_bytes": len(canonical(model["node"])),
              "full_domain_proved": False, "lean_acceptance": False,
              "exact_status": "no_accepted_candidate"}
    if result.success:
        numeric_residual = target - matrix @ result.x
        active = [i for i, x in enumerate(result.x) if x > 1e-9]
        tight = [i for i, x in enumerate(numeric_residual) if abs(x) < 2e-7]
        report.update(active_columns=len(active),
                      positive_numeric_residuals=int(sum(x > 2e-7 for x in numeric_residual)),
                      min_numeric_residual=float(min(numeric_residual)),
                      total_numeric_residual=float(sum(numeric_residual)),
                      tight_equations=len(tight), coefficient_scale=model["scale"])
        import sympy as sp
        cols = [model["integer_columns"][i] for i in active]
        hstart = model["hstart"]
        exact_target = model["integer_target"]
        equations = [[col[k] for col in cols] + [exact_target[k]] for k in tight]
        equations.append([int(i >= hstart) for i in active] + [1])
        rref_started = time.perf_counter()
        reduced, pivots = sp.Matrix(equations).rref()
        report.update(rref_seconds=time.perf_counter() - rref_started,
                      equation_rank=len(pivots),
                      equations_consistent=len(active) not in pivots)
        accepted = None
        if len(active) not in pivots:
            free = [i for i in range(len(active)) if i not in pivots]
            report["free_variables"] = len(free)
            pivot_rhs = [F(reduced[i, -1]) for i in range(len(pivots))]
            pivot_coeff = [[F(reduced[i, k]) for k in free] for i in range(len(pivots))]
            for exponent in range(0, 13) if free else (0,):
                denominator = 10**exponent
                values = [F(round(float(result.x[i]) * denominator), denominator)
                          for i in active]
                for j, rhs, coeff in zip(pivots, pivot_rhs, pivot_coeff):
                    values[j] = rhs - sum(q * values[k] for q, k in zip(coeff, free))
                residual = [t - sum(v * col[k] for v, col in zip(values, cols))
                            for k, t in enumerate(exact_target)]
                if (all(v >= 0 for v in values)
                        and sum(v for i, v in zip(active, values) if i >= hstart) == 1
                        and all(v >= 0 for v in residual)):
                    accepted = values, residual, exponent
                    break
        if accepted is not None:
            vals, residual, exponent = accepted
            values = [F(0)] * len(model["integer_columns"])
            for i, v in zip(active, vals):
                values[i] = v
            ids, squares, halves = model["ids"], model["squares"], model["halves"]
            products = [[int(i), int(j), str(v)] for (i, j), v in zip(ids, values[:len(ids)]) if v]
            square_terms = [[a, str(v)] for a, v in zip(squares, values[len(ids):hstart]) if v]
            selected, capacities = [], []
            for (mask, pivot, _), v in zip(halves, values[hstart:]):
                if not v:
                    continue
                low, ld = c.safe_lower_bound(model["e"], -c.B[mask])
                high, hd = c.safe_lower_bound(model["e"], c.B[mask] + model["eye"][pivot])
                capacities.append(low >= -F(1, 2) and high >= F(1, 2))
                selected.append([int(mask), int(pivot), str(v), ld, hd])
            assert selected and all(capacities), "Reject any unsafe capacity reconstruction"
            candidate = {"alpha": "2/5", "orientation": [],
                         "tree": ["q", [products, selected, square_terms]]}
            sys.path.insert(0, str(here / "conditional-right-82f0"))
            from check_conditional_right import load_checkers, totals
            checkers, bindings = load_checkers()
            vector = checkers["vector"](candidate, model["path"])
            matrix_report = checkers["matrix"](candidate, model["path"])
            candidate_raw = canonical(candidate["tree"])
            report.update(exact_status="both_conditional_fraction_checks_passed",
                          candidate=candidate["tree"],
                          candidate_leaf_bytes=len(candidate_raw),
                          candidate_leaf_sha256=hashlib.sha256(candidate_raw).hexdigest(),
                          strictly_smaller=len(candidate_raw) < report["original_leaf_bytes"],
                          exact_nonzero_residuals=sum(x > 0 for x in residual),
                          maximum_denominator_digits=max(len(str(v.denominator)) for v in vals),
                          free_variable_grid_exponent=exponent,
                          totals=totals(vector, matrix_report), verifier_bindings=bindings)
    report["elapsed_seconds"] = time.perf_counter() - started
    opts.output.parent.mkdir(parents=True, exist_ok=True)
    opts.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("candidate", "signed_path", "verifier_bindings")}), flush=True)


if __name__ == "__main__":
    main()
