"""Exact common-grid compression on the certificate's active rational face.

Session sess-20261211-2255-82f0. The input is explicitly a conditional
alpha=2/5 subtree. No facet, branch, mask, pivot or capacity dual changes.
When independent rounding fails, solve the original zero-residual equations
exactly and round only free variables. Full independent checkers are required
after compression; this program alone is never a theorem acceptance.
"""
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import argparse
import hashlib
import json
import time

import compress_common_grid as C

G = C.G
ROOT_NORMAL = [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0]
EXPONENTS = tuple(range(0, 13)) + (16, 20, 30)


def compress(packet, limit=None):
    assert packet["kind"] == "CONDITIONAL_SPARSE_HALF_SUBTREE"
    assert packet["alpha"] == "2/5" and packet["mask"] == 24574
    assert packet["heavy"] == sorted(G.HEAVY) and packet["orientation"] == []
    assert packet["full_domain_proved"] is False
    assumptions = packet["assumed_rows"]
    assert assumptions in ([[ROOT_NORMAL, "1/2"]], [[[-x for x in ROOT_NORMAL], "-1/2"]])
    output = deepcopy(packet)
    output["independent_validation"] = "pending_after_weight_compression"
    rows = [(tuple(-x for x in G.bits(mask)), -F(2, 5)) for mask in G.MAXIMAL]
    rows.append((tuple(int(v in G.HEAVY) for v in G.LABELS), F(1, 2)))
    rows.extend((tuple(a), F(b)) for a, b in assumptions)
    target = tuple(x / 25 for x in C.product(G.ONE, G.ONE))
    leaves = []

    def visit(node, depth):
        if node[0] == "b":
            _, a, b, left, right = node
            rows.append((tuple(a), F(b)))
            visit(left, depth + 1)
            rows[-1] = (tuple(-x for x in a), -F(b))
            visit(right, depth + 1)
            rows.pop()
            return
        assert node[0] in ("r", "q")
        if limit is not None and len(leaves) >= limit:
            return
        started = time.perf_counter()
        terms, halves = node[1][:2]
        squares = node[1][2] if node[0] == "q" else []
        normals = G.EYE + tuple(tuple(F(x) - b for x in a) for a, b in rows)
        coefficients = [C.product(normals[i], normals[j]) for i, j, _ in terms]
        coefficients += [C.product(tuple(map(F, normal)), tuple(map(F, normal))) for normal, _ in squares]
        coefficients += [C.energy(h[0], h[1]) for h in halves]
        weights = [F(t[2]) for t in terms] + [F(s[1]) for s in squares] + [F(h[2]) for h in halves]
        hstart = len(terms) + len(squares)
        assert all(q >= 0 for q in weights) and all(q > 0 for q in weights[hstart:])
        assert sum(weights[hstart:]) == 1

        def residuals(values):
            return [t - sum(q * col[k] for q, col in zip(values, coefficients))
                    for k, t in enumerate(target)]

        original_residuals = residuals(weights)
        assert all(q >= 0 for q in original_residuals)

        def valid(values):
            if (any(q < 0 for q in values) or any(q <= 0 for q in values[hstart:])
                    or sum(values[hstart:]) != 1):
                return None
            rs = residuals(values)
            return rs if all(q >= 0 for q in rs) else None

        chosen = None
        for exponent in EXPONENTS:
            denominator = 10**exponent
            mixture = C.largest_remainder(weights[hstart:], denominator)
            values = [F(C.nearest(q, denominator), denominator) for q in weights[:hstart]]
            values += [F(q, denominator) for q in mixture]
            rs = valid(values)
            if rs is not None:
                chosen = ("common_grid", exponent, values, rs)
                break
        zero_inds = [i for i, q in enumerate(original_residuals) if q == 0]
        pivots, free_count = (), None
        if chosen is None and zero_inds:
            import sympy as sp
            equations = [[col[k] for col in coefficients] + [target[k]] for k in zero_inds]
            equations.append([F(j >= hstart) for j in range(len(weights))] + [F(1)])
            reduced, pivots = sp.Matrix(equations).rref()
            assert len(weights) not in pivots, "Original exact point makes this system consistent"
            free = [j for j in range(len(weights)) if j not in pivots]
            free_count = len(free)
            pivot_rhs = [F(reduced[i, -1]) for i in range(len(pivots))]
            pivot_coefficients = [[F(reduced[i, k]) for k in free] for i in range(len(pivots))]
            for exponent in EXPONENTS:
                denominator = 10**exponent
                values = [F(C.nearest(q, denominator), denominator) for q in weights]
                for j, rhs, coeff in zip(pivots, pivot_rhs, pivot_coefficients):
                    values[j] = rhs - sum(q * values[k] for q, k in zip(coeff, free))
                rs = valid(values)
                if rs is not None:
                    chosen = ("active_face_common_free_grid", exponent, values, rs)
                    break
        if chosen is None:
            mode, exponent, values, rs = "unchanged_fallback", None, weights, original_residuals
        else:
            mode, exponent, values, rs = chosen
            for term, q in zip(terms, values[:len(terms)]):
                term[2] = str(q)
            for square, q in zip(squares, values[len(terms):hstart]):
                square[1] = str(q)
            for half, q in zip(halves, values[hstart:]):
                half[2] = str(q)
        item = {"index": len(leaves), "relative_depth": depth, "mode": mode,
                "exponent": exponent, "zero_residuals": len(zero_inds),
                "equation_rank": len(pivots), "free_variables": free_count,
                "weights_before": C.rational_metrics(weights),
                "weights_after": C.rational_metrics(values),
                "residuals_before": C.rational_metrics(original_residuals),
                "residuals_after": C.rational_metrics(rs),
                "elapsed_seconds": time.perf_counter() - started}
        leaves.append(item)
        if len(leaves) % 25 == 0 or mode == "active_face_common_free_grid":
            print(json.dumps({k: item[k] for k in ("index", "mode", "exponent", "zero_residuals", "equation_rank", "free_variables", "elapsed_seconds")}), flush=True)

    visit(output["subtree"], 0)
    before = C.erase_weights({"tree": packet["subtree"]})
    after = C.erase_weights({"tree": output["subtree"]})
    assert before == after
    return output, {"leaves": leaves, "all_nonweight_proof_data_unchanged": True,
                    "skeleton_sha256": hashlib.sha256(before).hexdigest(),
                    "explicit_assumed_rows": assumptions, "full_domain_proved": False,
                    "lean_acceptance": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, type=Path)
    parser.add_argument("--expected-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    start = time.perf_counter()
    raw = args.input.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == args.expected_sha256
    packet, report = compress(json.loads(raw), args.limit)
    new = json.dumps(packet, separators=(",", ":")).encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(new)
    leaves = report["leaves"]
    summary = {"status": "EXACT_CONDITIONAL_COMPRESSION_REQUIRES_INDEPENDENT_CHECKS",
               "input_sha256": args.expected_sha256,
               "output_sha256": hashlib.sha256(new).hexdigest(),
               "input_bytes": len(raw), "output_bytes": len(new),
               "leaves_processed": len(leaves), "limit": args.limit,
               "modes": {m: sum(x["mode"] == m for x in leaves) for m in sorted({x["mode"] for x in leaves})},
               "weight_characters_before": sum(x["weights_before"]["total_literal_characters"] for x in leaves),
               "weight_characters_after": sum(x["weights_after"]["total_literal_characters"] for x in leaves),
               "max_residual_denominator_digits_before": max(x["residuals_before"]["max_denominator_digits"] for x in leaves),
               "max_residual_denominator_digits_after": max(x["residuals_after"]["max_denominator_digits"] for x in leaves),
               "elapsed_seconds": time.perf_counter() - start,
               "full_domain_proved": False, "lean_acceptance": False}
    report.update(summary=summary, script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
