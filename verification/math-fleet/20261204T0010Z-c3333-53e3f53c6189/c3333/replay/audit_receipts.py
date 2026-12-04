#!/usr/bin/env python3
"""Read-only consistency review of completed replay data; never runs a solver."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent / "a214294-review"
RUN = REPO / "research/math-fleet/workers/w10/runs/20261203T1455Z-new-math"
EXPECTED_CNF = "83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a"
EXPECTED_PROOF = "80b37a68226f4059a7400d901de5948684f5816d9df97f199c1bd299f443c40c"
EXPECTED_COMMIT = "d29d7f9d190fbd19a99c676c38194ee0cb184cfe"


def digest(path):
    h = sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read(name):
    return json.loads((HERE / name).read_text())


def main():
    checks = []
    rebuild = read("rebuild-result.json")
    replay = read("replay-result.json")
    source_input = read("replay-input.json")
    restoration = read("restoration.json")
    provenance = read("software-provenance.json")
    rebuilt_input = read("rebuilt-input.json")
    controls = read("positive-controls.json")
    handoff = read("handoff.json")
    assert rebuild["source_commit"] == restoration["source_commit"] == handoff["source_commit"] == EXPECTED_COMMIT
    assert rebuild["status"] == "EXACT_CNF_REBUILT"
    assert replay["status"] == "UNSAT_REPORTED_WITH_TRACE"
    assert replay["cnf_sha256"] == rebuild["cnf_sha256"] == EXPECTED_CNF
    assert rebuilt_input["input_sha256"] == EXPECTED_CNF
    assert replay["cnf_variables"] == rebuild["variables"] == rebuilt_input["variables"] == 18642
    assert replay["cnf_clauses"] == rebuild["clauses"] == rebuilt_input["clauses"] == 352737
    checks.append("Pinned source, reconstructed model and replay identities agree.")
    cnf = HERE / "complete-c3333.cnf"
    assert digest(cnf) == EXPECTED_CNF
    assert cnf.stat().st_size == rebuild["cnf_bytes"] == 7799876
    with cnf.open() as stream:
        assert stream.readline().strip() == "p cnf 18642 352737"
        count = 0
        largest = 0
        for line in stream:
            integers = list(map(int, line.split()))
            assert integers and integers[-1] == 0
            assert 0 not in integers[:-1]
            largest = max(largest, *(abs(i) for i in integers))
            count += 1
    assert count == 352737 and largest == 18642
    checks.append("Frozen DIMACS hash, byte length, header, clause count and literal bounds agree.")
    proof = HERE / "complete-c3333.drat"
    assert proof.stat().st_size == replay["proof_bytes"] == 526998061
    assert digest(proof) == replay["proof_sha256"] == EXPECTED_PROOF
    checks.append("Final raw trace bytes and SHA-256 agree; no proof-validity claim follows from this check.")
    assert digest(HERE / "replay_with_proof.py") == replay["runner_sha256"]
    assert source_input["runner_sha256"] == replay["runner_sha256"]
    assert digest(Path(replay["pysolvers_module"])) == replay["pysolvers_sha256"]
    for item in provenance["files"]:
        assert digest(Path(item["path"])) == item["sha256"]
        assert Path(item["path"]).stat().st_size == item["bytes"]
    assert provenance["python_sat"] == replay["python_sat_version"] == "1.9.dev24"
    assert digest(HERE / "dependency-install.json") == provenance["install_report_sha256"]
    checks.append("Preserved runner, PySAT sources/native module, package version and install report match recorded hashes.")
    for item in restoration["source_files"]:
        assert digest(REPO / item["path"]) == item["sha256"]
        assert (REPO / item["path"]).stat().st_size == item["bytes"]
    for item in restoration["restored_files"]:
        assert digest(Path(item["restored_path"])) == item["sha256"]
        assert Path(item["restored_path"]).stat().st_size == item["bytes"]
    checks.append("All thirteen original inputs remain unchanged and all nine archived byte restorations match provenance.")
    assert len(restoration["source_files"]) == 13
    assert len(restoration["restored_files"]) == 9
    assert controls["status"] == "PASS" and controls["input_sha256"] == EXPECTED_CNF
    assert len(controls["positive_controls"]) == 4
    assert {c["quadrant"] for c in controls["positive_controls"]} == {0, 1, 2, 3}
    assert all(c["status"] == "SAT" and c["source_geometry_verified"] and
               c["inverse_assignment_verified"] and c["remapped_exact_cover_verified"]
               for c in controls["positive_controls"])
    assert controls["whole_board_positive_control_available"] is False
    checks.append("All four local positive controls pass and remain explicitly scoped to separate quadrants.")
    old = json.loads((RUN / "packing35/strategy/inlined-c3333-results/result.json").read_text())
    assert replay["solver_stats"] == old["solver_stats"]
    assert replay["limited_calls"] == old["limited_calls"] == 134
    assert replay["parameters"] == {"seed": 0, "with_proof": True, "conflicts_per_call": 10000}
    assert replay["assumptions"] == [] and replay["extra_clauses"] == []
    assert replay["elapsed_seconds"] < replay["seconds_budget"] == 900
    checks.append("No assumptions/extra clauses; seed, limited-call count and all solver statistics match the historical run.")
    console = [json.loads(line) for line in (HERE / "replay-console.log").read_text().splitlines()]
    assert console[0]["status"] == "STARTED"
    assert console[-1] == replay
    assert console[-2] == read("replay-progress.json")
    assert console[-2]["status"] == "UNSAT_REPORTED"
    assert console[-2]["proof_bytes_so_far"] == proof.stat().st_size
    assert all(a["limited_calls"] < b["limited_calls"] for a, b in zip(console[1:-2], console[2:-1]))
    checks.append("Console progression and final files agree, with increasing call counts and complete final trace size.")
    assert replay["proof_checked"] is False and replay["official_checked"] is False
    assert replay["full_root_solved"] is False and handoff["official_checked"] is False
    assert handoff["full_root_solved"] is False
    checks.append("Receipts preserve the distinction between solver replay, independent certification and the official full target.")
    result = {"status": "PASS", "reviewed_utc": datetime.now(timezone.utc).isoformat(),
              "reviewer": "Independent standard-library recomputation of receipt/file consistency; no solver execution.",
              "checks": checks, "checks_passed": len(checks),
              "source_commit": EXPECTED_COMMIT, "cnf_sha256": EXPECTED_CNF,
              "proof_sha256": EXPECTED_PROOF, "trace_semantics_checked": False,
              "independent_trace_verifier_owner": "/root/w10_publication",
              "official_checked": False, "full_root_solved": False,
              "resource_note": "The executed runner is preserved byte-for-byte and did not enforce a dynamic disk cap. No further run will use it without a cap. Compression waits for trimming results."}
    (HERE / "receipt-review.json").write_text(json.dumps(result, indent=2) + "\n")
    # The manifest excludes itself, so every listed file can be hashed exactly.
    files = []
    for path in sorted(HERE.rglob("*")):
        if path.is_file() and path.name != "file-manifest.json":
            files.append({"path": str(path.relative_to(HERE)),
                          "bytes": path.stat().st_size, "sha256": digest(path)})
    manifest = {"created_utc": datetime.now(timezone.utc).isoformat(),
                "base_directory": str(HERE), "source_commit": EXPECTED_COMMIT,
                "file_count": len(files), "total_bytes": sum(f["bytes"] for f in files),
                "self_excluded": "file-manifest.json", "files": files}
    (HERE / "file-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "checks_passed": len(checks),
                      "files_manifested": len(files), "total_bytes": manifest["total_bytes"]}))


if __name__ == "__main__":
    main()
