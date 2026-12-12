"""Independently check one complete frontier subtree under its exact prefix.

Session sess-20261211-2255-82f0. Both pinned Fraction checkers are used without
changing their mathematical checks. Every initial signed row is passed in its
original order; no result here asserts a full-domain or Lean theorem.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import sys
import time

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
sys.path.insert(0, str(HERE / "conditional-right-82f0"))
from check_conditional_right import load_checkers, totals


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--request", type=Path, required=True)
    cli.add_argument("--request-sha256", required=True)
    cli.add_argument("--packet-sha256", required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    request_raw = args.request.read_bytes()
    assert sha(request_raw) == args.request_sha256
    request = json.loads(request_raw)
    assert request["kind"] == "ASSIGNED_CONDITIONAL_D1_OPEN_FRONTIER_CELL"
    frontier_raw = (OWNED / request["frontier_path"]).read_bytes()
    assert sha(frontier_raw) == request["frontier_sha256"]
    frontier = json.loads(frontier_raw)
    assert request["initial_assumptions"] in frontier["open_signed_paths"]
    packet_path = OWNED / request["output_directory"] / "candidate.json"
    raw = packet_path.read_bytes()
    assert sha(raw) == args.packet_sha256
    packet = json.loads(raw)
    assert packet["kind"] == "CONDITIONAL_D1_FRONTIER_SUBTREE"
    assert packet["request_sha256"] == args.request_sha256
    for field in ("alpha", "mask", "labels", "heavy", "orientation", "initial_assumptions", "cell_id", "full_domain_proved"):
        assert packet[field] == request[field], field
    assert packet["alpha"] == "2/5" and packet["mask"] == 24574
    assert packet["labels"] == list(range(1, 13)) + [14]
    assert packet["heavy"] == [1, 2, 3, 4, 5, 6, 7, 9] and packet["orientation"] == []
    assert packet["full_domain_proved"] is False and packet["lean_acceptance"] is False
    checkers, bindings = load_checkers()
    value = {"alpha": "2/5", "orientation": [], "tree": packet["subtree"]}
    start = time.perf_counter()
    vector = checkers["vector"](value, request["initial_assumptions"])
    print(json.dumps({"status": "conditional_vector_passed", "cell_id": request["cell_id"], "leaves": len(vector)}), flush=True)
    matrix = checkers["matrix"](value, request["initial_assumptions"])
    report = {"kind": "EXACT_CONDITIONAL_FRONTIER_CELL_REVIEW",
              "status": "both_conditional_fraction_checks_passed",
              "cell_id": request["cell_id"], "request_sha256": args.request_sha256,
              "packet_sha256": args.packet_sha256, "packet_bytes": len(raw),
              "frontier_sha256": request["frontier_sha256"],
              "initial_assumptions": request["initial_assumptions"],
              "alpha": "2/5", "mask": 24574, "heavy": packet["heavy"],
              "labels": packet["labels"], "orientation": [],
              "full_domain_proved": False, "lean_acceptance": False,
              "verifier_bindings": bindings, "totals": totals(vector, matrix),
              "relative_max_depth": matrix["max_depth"],
              "vector_leaf_details": vector, "matrix_leaf_details": matrix["leaf_details"],
              "checker_sha256": sha(Path(__file__).read_bytes()),
              "checked_at_utc": datetime.now(timezone.utc).isoformat(),
              "elapsed_seconds": time.perf_counter() - start}
    out = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    args.output.write_bytes(out)
    print(json.dumps({k: report[k] for k in ("kind", "status", "cell_id", "packet_sha256", "totals", "elapsed_seconds", "full_domain_proved", "lean_acceptance")}
                     | {"report_sha256": sha(out), "report": str(args.output)}), flush=True)


if __name__ == "__main__":
    main()
