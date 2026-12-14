"""Exact conditional-only review of the D1 alpha=2/5 RIGHT subtree.

The two pinned full-domain Fraction verifiers are loaded unchanged. Their
entry functions are adapted in memory by one explicit rows.extend insertion
before traversal. All graph, capacity, mixture, product, square, and residual
checks remain unchanged. The original files are never rewritten.

A completed conditional subtree is checked under exactly the saved root's
RIGHT assumption. For --partial, every saved leaf is checked under its full
signed path, and the saved split records authenticate path reachability.
Neither mode establishes the full-domain theorem or a Lean verdict.
"""
from pathlib import Path
from fractions import Fraction as F
from datetime import datetime, timezone
import argparse
import hashlib
import importlib.util
import inspect
import json
import sys
import time

from run_conditional_right import HERE, OWNED, INITIAL, CONTEXT, LABELS, HEAVY

VERIFIERS = {
    "vector": ("review/rational-squares/verify_rlt_squares.py", "715972a0a9efc5c40cb008039b4e930399e5cd66a45b19326e3bec4b03f8a1de"),
    "matrix": ("review/rational-squares/independent_square_review.py", "9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af"),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_checkers():
    functions, bindings = {}, []
    sys.path.insert(0, str(OWNED / "review/rational-squares"))
    old_argv = sys.argv
    sys.argv = [__file__, "--certificate", str(HERE / "right-subtree.conditional.json"),
                "--mask", "24574", "--heavy", ",".join(map(str, HEAVY)), "--alpha", "2/5"]
    try:
        for kind, (rel, digest) in VERIFIERS.items():
            path = OWNED / rel
            raw = path.read_bytes()
            assert sha(raw) == digest, "Verifier source changed"
            spec = importlib.util.spec_from_file_location("conditional_review_"+kind, path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            if kind == "vector":
                original = inspect.getsource(module.verify)
                old_name, new_name = "def verify(packet):", "def verify_conditional(packet, assumptions):"
                anchor = "    stats = []\n"
                addition = "    rows.extend((tuple(a), F(b)) for a, b in assumptions)\n"
                function_name = "verify_conditional"
            else:
                original = inspect.getsource(module.check)
                old_name, new_name = "def check(packet):", "def check_conditional(packet, assumptions):"
                anchor = "    leaves = []\n"
                addition = "    rows.extend((tuple(a), Q(b)) for a, b in assumptions)\n"
                function_name = "check_conditional"
            assert original.count(old_name) == original.count(anchor) == 1
            derived = original.replace(old_name, new_name).replace(anchor, addition+anchor)
            namespace = dict(vars(module))
            exec(compile(derived, "<conditional-"+kind+">", "exec"), namespace)
            functions[kind] = namespace[function_name]
            bindings.append({"kind": kind, "path": rel, "source_sha256": digest,
                             "original_function_sha256": sha(original.encode()),
                             "derived_function_sha256": sha(derived.encode()),
                             "only_change": "Add explicit assumptions to rows before traversal; rename entry and add argument."})
    finally:
        sys.argv = old_argv
    return functions, bindings


def key(path):
    assert isinstance(path, list)
    out = []
    for normal, rhs in path:
        assert len(normal) == 13 and all(type(x) is int for x in normal)
        out.append((tuple(normal), str(F(rhs))))
    assert out[:1] == [(tuple(INITIAL[0][0]), INITIAL[0][1])], "Missing or changed RIGHT assumption"
    return tuple(out)


def path_from_key(value):
    return [[list(a), b] for a, b in value]


def totals(vector, matrix):
    v = {"leaves": len(vector),
         "product_multipliers": sum(x["product_multipliers"] for x in vector),
         "half_instances": sum(x["feasible_halves"] for x in vector),
         "square_multipliers": sum(x["square_multipliers"] for x in vector)}
    assert all(matrix[k] == value for k, value in v.items())
    v.update(capacity_duals=matrix["capacity_duals"],
             symmetric_matrix_entries_checked=matrix["symmetric_matrix_entries_checked"])
    return v


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--partial", action="store_true", help="Check saved closed cells with their full conditional paths")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    functions, bindings = load_checkers()
    start = time.perf_counter()
    report = dict(CONTEXT, checker_sha256=sha(Path(__file__).read_bytes()),
                  checked_at_utc=datetime.now(timezone.utc).isoformat(),
                  verifier_bindings=bindings, status="conditional_exact_rational_checks_passed",
                  check_mode="saved_conditional_cells" if args.partial else "complete_conditional_subtree")
    if not args.partial:
        packet_path = HERE / "right-subtree.conditional.json"
        raw = packet_path.read_bytes()
        packet = json.loads(raw)
        assert packet["kind"] == CONTEXT["kind"]
        assert packet["alpha"] == "2/5" and packet["orientation"] == []
        assert packet["labels"] == LABELS and packet["heavy"] == HEAVY and packet["mask"] == 24574
        assert packet["initial_assumptions"] == INITIAL
        assert packet["full_domain_proved"] is False and packet["lean_acceptance"] is False
        vector = functions["vector"](packet, INITIAL)
        matrix = functions["matrix"](packet, INITIAL)
        report.update(packet_sha256=sha(raw), packet_bytes=len(raw), totals=totals(vector, matrix),
                      vector_leaves=vector, matrix_leaf_details=matrix["leaf_details"],
                      relative_max_depth=matrix["max_depth"], conditional_subtree_complete=True)
    else:
        records, skipped = {}, []
        for path in sorted((HERE / "right-subtree.conditional-nodes").glob("*.json")):
            raw = path.read_bytes()
            try:
                value = json.loads(raw)
            except (json.JSONDecodeError, UnicodeDecodeError):
                skipped.append(path.name)
                continue
            assert value["alpha"] == "2/5" and value["initial_assumptions"] == INITIAL
            assert value["conditional_scope"] == "root-right" and value["full_domain_proved"] is False
            k = key(value["path"])
            assert k not in records
            records[k] = (value, path.name, sha(raw))
        root_key = key(INITIAL)
        reached, leaves, open_cells = set(), [], []

        def walk(k):
            if k not in records:
                open_cells.append(path_from_key(k))
                return
            assert k not in reached
            reached.add(k)
            value, name, digest = records[k]
            if "tree" in value:
                packet = {"alpha": "2/5", "orientation": [], "tree": value["tree"]}
                assert packet["tree"][0] in ("r", "q")
                assumptions = path_from_key(k)
                vector = functions["vector"](packet, assumptions)
                matrix = functions["matrix"](packet, assumptions)
                leaves.append({"record": name, "record_sha256": digest,
                               "signed_path": assumptions, "totals": totals(vector, matrix)})
                return
            normal, rhs = value["split"]
            assert len(normal) == 13 and all(type(x) is int for x in normal)
            walk(k+((tuple(normal), str(F(rhs))),))
            walk(k+((tuple(-x for x in normal), str(-F(rhs))),))

        walk(root_key)
        assert reached == set(records), "Unreachable saved record"
        count_keys = ("leaves", "product_multipliers", "half_instances", "square_multipliers",
                      "capacity_duals", "symmetric_matrix_entries_checked")
        report.update(totals={k: sum(leaf["totals"][k] for leaf in leaves) for k in count_keys},
                      checked_leaf_records=leaves, records=len(records),
                      open_signed_paths=open_cells, open_cells=len(open_cells),
                      skipped_partial_records=skipped,
                      conditional_subtree_complete=not open_cells)
    report["elapsed_seconds"] = time.perf_counter()-start
    raw = (json.dumps(report, sort_keys=True, indent=2)+"\n").encode()
    args.output.write_bytes(raw)
    print(json.dumps({k: report[k] for k in ("kind", "status", "check_mode", "initial_assumptions", "full_domain_proved", "lean_acceptance", "conditional_subtree_complete", "totals", "elapsed_seconds")}
                     | {"report": str(args.output), "report_sha256": sha(raw)}, sort_keys=True))


if __name__ == "__main__":
    main()
