#!/usr/bin/env python3
"""Run the unchanged cbfc linter on all seven exact peer-Root Group256 stages."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[5]
BASE = HERE.parent
OMA = REPO.parent / "oma"
RECEIPTS = HERE / "current-lint"
UPSTREAM = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
REQUEST_SHA256 = "2a71852df24b3664fff4ded30761496578770e46a4ec32bdedd23e90fe1dc874"
ROOT = {"path": "lemmas/E107Session8f15/Root.lean", "bytes": 322143,
        "sha256": "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2",
        "git_blob": "6fb29295a576e9150d58b399930e0c6f0d6d208c"}
ROOT_COMMIT = "ae6d33ac2615c421cf86405e6ba7f2945247c779"


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def save(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists(), path
    path.write_bytes(raw)


def main():
    original = (BASE / "request.json").read_bytes()
    assert fp(original)["sha256"] == REQUEST_SHA256
    request = json.loads(original)
    assert request["upstream"]["commit"] == UPSTREAM
    stages = request["stages"]
    assert [r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf06", "leaf07", "leaf08", "leaf09"]
    stages[0].update(source_path=ROOT["path"], **pin(ROOT))
    root_raw = (REPO / ROOT["path"]).read_bytes()
    assert fp(root_raw) == pin(ROOT)
    assert subprocess.check_output(["git", "-C", str(REPO), "show", ROOT_COMMIT + ":" + ROOT["path"]]) == root_raw
    paths = {"tools/lint.py", "data/catalog.json", "data/extra.json", "data/extra2.json",
             "data/extra3.json.gz", "data/placeholders.json"}
    inputs = [r for r in request["upstream"]["trusted_files"] if r["path"] in paths] + request["canonical"]
    assert len(inputs) == 12 and {r["path"] for r in inputs[:6]} == paths
    RECEIPTS.mkdir(parents=True, exist_ok=True)
    report = {"status": "RUNNING_CURRENT_STATIC_LINT_ONLY", "upstream_pin": UPSTREAM,
              "source_checkpoint": "b5012b2d734fa405d1414527f566b47cf9d79d0d",
              "peer_root_checkpoint": ROOT_COMMIT, "peer_root_source": ROOT,
              "historical_request": {"path": str((BASE / "request.json").relative_to(REPO)), **fp(original)},
              "started_at_utc": datetime.now(timezone.utc).isoformat(),
              "script": fp(Path(__file__).read_bytes()), "inputs": inputs, "stages": [],
              "Lean_executed": False, "kernel_acceptance_claimed": False}
    output = RECEIPTS / "review.json"

    def write_report():
        output.write_text(json.dumps(report, indent=2) + "\n")

    write_report()
    with tempfile.TemporaryDirectory(prefix="lint-overlay-", dir=HERE) as temporary:
        overlay = Path(temporary)
        for row in inputs:
            raw = subprocess.check_output(["git", "-C", str(OMA), "show", UPSTREAM + ":" + row["path"]])
            assert fp(raw) == pin(row)
            save(overlay / row["path"], raw)
        for stage in stages:
            raw = (REPO / stage["source_path"]).read_bytes()
            assert fp(raw) == pin(stage)
            save(overlay / stage["path"], raw)
            argv = [sys.executable, "-I", "tools/lint.py", stage["path"], "data/catalog.json"]
            began = time.monotonic()
            result = subprocess.run(argv, cwd=overlay, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
            elapsed = time.monotonic() - began
            (RECEIPTS / (stage["id"] + ".stdout")).write_bytes(result.stdout)
            (RECEIPTS / (stage["id"] + ".stderr")).write_bytes(result.stderr)
            verdict = json.loads(result.stdout)
            assert verdict["file"] == stage["path"]
            for key in ("type", "problem", "theorem", "imports", "target"):
                assert verdict[key] == stage["expected"][key], (stage["id"], key)
            if "module" in stage["expected"]:
                assert verdict["module"] == stage["expected"]["module"]
            assert len(verdict.get("hypotheses", [])) == stage["hypothesis_count"]
            report["stages"].append({"id": stage["id"], "path": stage["path"],
                "source_path": stage["source_path"], "source": pin(stage),
                "hypothesis_count": stage["hypothesis_count"], "argv": argv, "cwd": str(overlay),
                "exit_code": result.returncode, "seconds": round(elapsed, 3),
                "stdout": fp(result.stdout), "stderr": fp(result.stderr), "verdict": verdict})
            write_report()
            print(json.dumps({"stage": stage["id"], "exit_code": result.returncode,
                              "ok": verdict.get("ok"), "errors": verdict.get("errors")}), flush=True)
        for row in inputs:
            assert fp((overlay / row["path"]).read_bytes()) == pin(row)
        for stage in stages:
            assert fp((overlay / stage["path"]).read_bytes()) == pin(stage)
            assert fp((REPO / stage["source_path"]).read_bytes()) == pin(stage)
    accepted = all(r["exit_code"] == 0 and r["verdict"]["ok"] is True
                   and r["verdict"]["errors"] == [] and r["stderr"]["bytes"] == 0
                   for r in report["stages"])
    assert len(report["stages"]) == 7
    report.update(status="CURRENT_STATIC_LINT_PASS" if accepted else "CURRENT_STATIC_LINT_FAILED",
                  all_input_and_candidate_hashes_unchanged=True, temporary_overlay_removed=True,
                  completed_at_utc=datetime.now(timezone.utc).isoformat(),
                  limitation="Static lint only. The unchanged stock-root stage must elaborate the peer candidate; all stock/native/fresh-kernel acceptance remains pending.")
    write_report()
    print(json.dumps({"status": report["status"], "report": str(output.relative_to(REPO)), **fp(output.read_bytes())}), flush=True)
    return 0 if accepted else 1


if __name__ == "__main__":
    raise SystemExit(main())
