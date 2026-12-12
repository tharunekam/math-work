"""Replay either saved root child under its one explicit signed halfspace.

This is a conditional adapter, not a full-domain verifier. It uses exactly
the two pinned checker functions and transparent row insertion documented
in check_conditional_right.py. Original checker files are unchanged.
"""
from pathlib import Path
from fractions import Fraction as F
from datetime import datetime, timezone
import argparse
import hashlib
import json
import time

from check_conditional_right import load_checkers, totals
from run_conditional_right import NORMAL, HEAVY, LABELS


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packet", type=Path, required=True)
    cli.add_argument("--side", choices=("left", "right"), required=True)
    cli.add_argument("--expected-sha256", required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    raw = args.packet.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == args.expected_sha256, "Conditional input hash mismatch"
    source = json.loads(raw)
    sign = 1 if args.side == "left" else -1
    assumptions = [[[sign*x for x in NORMAL], str(sign*F(1, 2))]]
    assert source["alpha"] == "2/5" and source["orientation"] == []
    assert source["mask"] == 24574 and source["heavy"] == HEAVY
    assert source["full_domain_proved"] is False
    assert source.get("assumed_rows", source.get("initial_assumptions")) == assumptions
    if "assumed_rows" in source and "initial_assumptions" in source:
        assert source["assumed_rows"] == source["initial_assumptions"]
    assert ("subtree" in source) != ("tree" in source)
    packet = {"alpha": "2/5", "orientation": [],
              "tree": source.get("subtree", source.get("tree"))}
    checks, bindings = load_checkers()
    started = time.perf_counter()
    t = time.perf_counter()
    vector = checks["vector"](packet, assumptions)
    vector_elapsed = time.perf_counter()-t
    print(json.dumps({"status": "conditional_vector_check_passed", "side": args.side,
                      "assumed_rows": assumptions, "leaves": len(vector),
                      "full_domain_proved": False, "elapsed_seconds": vector_elapsed}), flush=True)
    t = time.perf_counter()
    matrix = checks["matrix"](packet, assumptions)
    matrix_elapsed = time.perf_counter()-t
    report = {
        "kind": "EXACT_CONDITIONAL_ROOT_CHILD_REVIEW",
        "status": "both_conditional_fraction_checks_passed",
        "side": args.side, "alpha": "2/5", "mask": 24574,
        "labels": LABELS, "heavy": HEAVY, "orientation": [],
        "assumed_rows": assumptions,
        "assumption_semantics": "Each [a,b] asserts a dot w >= b.",
        "full_domain_proved": False, "lean_acceptance": False,
        "input_path": str(args.packet.resolve()), "input_bytes": len(raw), "input_sha256": digest,
        "conditional_adapter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "checker_loader_sha256": hashlib.sha256(Path(__file__).with_name("check_conditional_right.py").read_bytes()).hexdigest(),
        "verifier_bindings": bindings,
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "vector_seconds": vector_elapsed, "matrix_seconds": matrix_elapsed,
        "elapsed_seconds": time.perf_counter()-started,
        "totals": totals(vector, matrix), "splits": matrix["splits"],
        "relative_max_depth": matrix["max_depth"],
        "vector_leaf_details": vector, "matrix_leaf_details": matrix["leaf_details"],
    }
    encoded = (json.dumps(report, sort_keys=True, indent=2)+"\n").encode()
    args.output.write_bytes(encoded)
    print(json.dumps({k: report[k] for k in ("kind", "status", "side", "assumed_rows",
                                            "full_domain_proved", "totals", "relative_max_depth", "elapsed_seconds")}
                     | {"report": str(args.output), "report_sha256": hashlib.sha256(encoded).hexdigest()}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
