#!/usr/bin/env python3
"""Summarize saved primary verdicts without manufacturing missing statuses."""
from hashlib import sha256
import json
from pathlib import Path
import sys

out = Path(sys.argv[1])


def data(path):
    return json.loads(path.read_text()) if path.is_file() else {}


def exit_code(name):
    path = out / name
    return int(path.read_text()) if path.is_file() else None


stage = data(out / "stage.json")
record = {
    "kind": "official_checker_preflight",
    "submitted": False,
    "official_checker_run": exit_code("statements.check.exit") is not None,
    "canonical_acceptance": False,
    "proof_in_canonical_main": False if stage.get("status") == "ready" else None,
    "stage": stage.get("status"),
    "canonical_commit": stage.get("canonical_commit"),
    "evidence_commit": (out / "evidence-commit.txt").read_text().strip(),
    "runner_exit": exit_code("runner.exit"),
    "targets": {},
}
for lane in ("statements", "proofs"):
    path = out / (lane + ".verdict.json")
    verdict = data(path)
    entry = {
        "file": f"{lane}/mo-455291.lean",
        "source_sha256": stage.get(lane + "_checked_sha256"),
        "check_exit": exit_code(lane + ".check.exit"),
        "lint_exit": exit_code(lane + ".lint.exit"),
        "verdict": verdict.get("verdict"),
        "reason": verdict.get("reason"),
        "declaration": verdict.get("theorem"),
        "verdict_sha256": sha256(path.read_bytes()).hexdigest() if path.exists() else None,
    }
    entry["accepted"] = entry["check_exit"] == entry["lint_exit"] == 0 and entry["verdict"] == "accepted"
    record["targets"][lane] = entry
v = data(out / "proofs.verdict.json")
record["passed"] = (record["stage"] == "ready" and record["runner_exit"] == 0
                    and all(t["accepted"] for t in record["targets"].values())
                    and v.get("theorem") == "OMA.solution"
                    and v.get("imports") == "OMAStatements.S_mo_455291"
                    and v.get("target") == "type_of% @OMA.S_mo_455291.main")
(out / "official-preflight.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2))
sys.exit(0 if record["passed"] else 1)
