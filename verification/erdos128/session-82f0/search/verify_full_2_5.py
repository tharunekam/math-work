"""Run both unchanged pinned full-domain rational checkers in fresh processes.

Session sess-20261211-2255-82f0. This is a finite rational proof receipt for
the exact13-vertex D1 donor at alpha=2/5. It is separate from Lean kernel
acceptance and from the registered16-vertex parent theorem.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

OWNED = Path(__file__).resolve().parent.parent
PINS = {
    "verify_rlt_squares.py": "715972a0a9efc5c40cb008039b4e930399e5cd66a45b19326e3bec4b03f8a1de",
    "independent_square_review.py": "9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af",
    "verify.py": "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667",
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packet", required=True, type=Path)
    cli.add_argument("--expected-sha256", required=True)
    cli.add_argument("--output-directory", required=True, type=Path)
    args = cli.parse_args()
    raw = args.packet.read_bytes()
    assert sha(raw) == args.expected_sha256
    packet = json.loads(raw)
    assert set(packet) == {"alpha", "orientation", "tree"}
    assert packet["alpha"] == "2/5" and packet["orientation"] == []
    assert packet["tree"][:3] == ["b", [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0], "1/2"]
    reviewer = OWNED / "review/rational-squares"
    bindings = []
    for name, expected in PINS.items():
        source = (reviewer / name).read_bytes()
        assert sha(source) == expected, name
        bindings.append({"path": str(reviewer / name), "sha256": expected, "bytes": len(source)})
    args.output_directory.mkdir(parents=True, exist_ok=True)
    commands = {
        "vector": [sys.executable, str(reviewer / "verify_rlt_squares.py"),
                   "--certificate", str(args.packet.resolve()), "--mask", "24574",
                   "--heavy", "1,2,3,4,5,6,7,9", "--alpha", "2/5"],
        "matrix": [sys.executable, str(reviewer / "independent_square_review.py"), str(args.packet.resolve())],
    }
    environment = dict(os.environ)
    for name in ("PYTHONPATH", "PYTHONHOME", "PYTHONSAFEPATH"):
        environment.pop(name, None)
    started = datetime.now(timezone.utc).isoformat()
    elapsed_start = time.perf_counter()

    def run(kind):
        before = time.perf_counter()
        stdout_path = args.output_directory / (kind + ".stdout.json")
        stderr_path = args.output_directory / (kind + ".stderr")
        with stdout_path.open("wb") as out, stderr_path.open("wb") as err:
            process = subprocess.run(commands[kind], stdout=out, stderr=err,
                                     env=environment, timeout=1800)
        item = {"checker": kind, "command": commands[kind], "exit_code": process.returncode,
                "elapsed_seconds": time.perf_counter() - before,
                "stdout_path": str(stdout_path), "stdout_sha256": sha(stdout_path.read_bytes()),
                "stderr_path": str(stderr_path), "stderr_sha256": sha(stderr_path.read_bytes())}
        (args.output_directory / (kind + ".process.json")).write_text(json.dumps(item, sort_keys=True, indent=2) + "\n")
        return item

    processes = {}
    with ThreadPoolExecutor(max_workers=2) as pool:
        for future in as_completed([pool.submit(run, k) for k in commands]):
            item = future.result()
            processes[item["checker"]] = item
            print(json.dumps({"event": "full_domain_checker_finished", **item}), flush=True)
    assert all(x["exit_code"] == 0 for x in processes.values()), "A full-domain checker failed"
    assert sha(args.packet.read_bytes()) == args.expected_sha256
    for name, expected in PINS.items():
        assert sha((reviewer / name).read_bytes()) == expected
    vector = json.loads((args.output_directory / "vector.stdout.json").read_bytes())
    matrix = json.loads((args.output_directory / "matrix.stdout.json").read_bytes())
    labels = list(range(1, 13)) + [14]
    heavy = [1, 2, 3, 4, 5, 6, 7, 9]
    assert vector["sha256"] == matrix["certificate_sha256"] == args.expected_sha256
    assert vector["alpha"] == matrix["alpha"] == "2/5"
    assert vector["vertices"] == matrix["labels"] == labels
    assert vector["heavy"] == matrix["heavy"] == heavy
    assert vector["order_assumptions"] == matrix["order_assumptions"] == []
    assert matrix["undirected_edges"] == 28 and matrix["maximal_independent_sets"] == 20
    assert matrix["status"] == "independent_exact_rational_matrix_check_passed"
    totals = {"leaves": len(vector["leaves"]),
              "product_multipliers": sum(x["product_multipliers"] for x in vector["leaves"]),
              "half_instances": sum(x["feasible_halves"] for x in vector["leaves"]),
              "square_multipliers": sum(x["square_multipliers"] for x in vector["leaves"])}
    assert all(matrix[k] == value for k, value in totals.items())
    totals.update({k: matrix[k] for k in ("capacity_duals", "symmetric_matrix_entries_checked", "splits", "max_depth", "q_leaves", "r_leaves")})
    assert totals["leaves"] == 1694 and totals["splits"] == 1693
    assert matrix["capacity_duals"] == 2 * totals["half_instances"]
    assert matrix["symmetric_matrix_entries_checked"] == 13 * 13 * totals["leaves"]
    report = {"kind": "FULL_D1_EXACT_RATIONAL_VERIFICATION_RECEIPT",
              "status": "both_unchanged_full_domain_fraction_checkers_passed",
              "session_id": "sess-20261211-2255-82f0", "alpha": "2/5", "mask": 24574,
              "labels": labels, "heavy": heavy, "orientation": [], "extra_halfspace_assumptions": [],
              "full_donor_domain_exact_rational_pass": True,
              "lean_kernel_verdict": False, "registered_root_proved": False,
              "certificate_sha256": args.expected_sha256, "certificate_bytes": len(raw),
              "checker_source_bindings": bindings, "checker_processes": processes,
              "started_at_utc": started, "finished_at_utc": datetime.now(timezone.utc).isoformat(),
              "elapsed_seconds": time.perf_counter() - elapsed_start,
              "python_executable": sys.executable, "python_version": sys.version,
              "wrapper_sha256": sha(Path(__file__).read_bytes()), "totals": totals}
    output = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    target = args.output_directory / "receipt.json"
    target.write_bytes(output)
    print(json.dumps({"status": report["status"], "certificate_sha256": args.expected_sha256,
                      "totals": totals, "receipt": str(target), "receipt_sha256": sha(output),
                      "lean_kernel_verdict": False, "registered_root_proved": False}), flush=True)


if __name__ == "__main__":
    main()
