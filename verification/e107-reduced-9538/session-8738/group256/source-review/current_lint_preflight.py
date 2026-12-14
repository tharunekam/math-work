#!/usr/bin/env python3
"""Run unmodified cbfc lint on seven byte-pinned stages in an isolated overlay."""
from pathlib import Path
import datetime
import hashlib
import json
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
OMA = REPO.parent / "oma"
OVERLAY = REPO.parent / "audit/group256-current-lint-8738/overlay"
RECEIPTS = HERE / "current-lint"
PIN = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
MANIFEST_SHA = "9650ad89c9497a6382507a70c84401a4b5da7e294ba06175668dfbd1c64d4fb6"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def save(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, "Existing overlay bytes differ: " + str(path)
    else:
        path.write_bytes(raw)


def main():
    manifest_raw = (HERE.parent / "source-manifest.json").read_bytes()
    assert hashlib.sha256(manifest_raw).hexdigest() == MANIFEST_SHA
    manifest = json.loads(manifest_raw)
    baseline = json.loads((HERE.parent / "gate/baseline/request.json").read_bytes())
    RECEIPTS.mkdir(parents=True, exist_ok=True)
    inputs = []
    upstream_paths = ["tools/lint.py", "data/catalog.json", "data/extra.json", "data/extra2.json",
                      "data/extra3.json.gz", "data/placeholders.json"]
    upstream_paths += [r["path"] for r in baseline["canonical"]]
    canonical_pins = {r["path"]: r for r in baseline["canonical"]}
    for path in upstream_paths:
        raw = subprocess.check_output(["git", "-C", str(OMA), "show", PIN + ":" + path])
        actual = identity(raw)
        if path in canonical_pins:
            assert actual == {k: canonical_pins[path][k] for k in actual}
        save(OVERLAY / path, raw)
        inputs.append({"path": path, **actual})
    source_rows = {r["id"]: r for r in manifest["written_sources"]}
    prereqs = {Path(r["path"]).name: r for r in manifest["read_only_prerequisites"]}
    root_name = Path(baseline["stages"][0]["path"]).name
    quadrant_name = root_name.removesuffix(".lean") + ".H2.R2.lean"
    intermediate_name = quadrant_name.removesuffix(".lean") + ".H1.R1.lean"
    stages = [
        {"id": "root", "path": "reductions/" + root_name, "source_path": prereqs["Root.lean"]["path"],
         "source": prereqs["Root.lean"], "type": "reduction", "hypothesis_count": 4},
        {"id": "quadrant", "path": "reductions/" + quadrant_name,
         "source_path": prereqs["Quadrant.lean"]["path"], "source": prereqs["Quadrant.lean"],
         "type": "reduction", "hypothesis_count": 4},
        {"id": "intermediate", "path": "reductions/" + intermediate_name,
         "source_path": source_rows["intermediate"]["path"], "source": source_rows["intermediate"],
         "type": "reduction", "hypothesis_count": 4}]
    for i, number in enumerate(range(6, 10), 1):
        row = source_rows["leaf" + str(number).zfill(2)]
        stages.append({"id": row["id"], "path": "proofs/" + intermediate_name.removesuffix(".lean") + ".H" + str(i) + ".lean",
                       "source_path": row["path"], "source": row, "type": "step", "hypothesis_count": 0})
    report = {"status": "RUNNING_STATIC_LINT_ONLY", "upstream_pin": PIN,
              "source_manifest_sha256": MANIFEST_SHA,
              "started_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "script": identity(Path(__file__).read_bytes()), "inputs": inputs, "stages": [],
              "lean_executed": False, "kernel_acceptance_claimed": False}
    output = RECEIPTS / "review.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    for stage in stages:
        raw = (REPO / stage["source_path"]).read_bytes()
        expected = {k: stage["source"][k] for k in ("bytes", "sha256", "git_blob")}
        assert identity(raw) == expected
        save(OVERLAY / stage["path"], raw)
        argv = [sys.executable, "-I", "tools/lint.py", stage["path"], "data/catalog.json"]
        started = time.monotonic()
        result = subprocess.run(argv, cwd=OVERLAY, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=150)
        duration = time.monotonic() - started
        (RECEIPTS / (stage["id"] + ".stdout")).write_bytes(result.stdout)
        (RECEIPTS / (stage["id"] + ".stderr")).write_bytes(result.stderr)
        verdict = json.loads(result.stdout)
        assert verdict["file"] == stage["path"]
        assert verdict["type"] == stage["type"]
        assert len(verdict.get("hypotheses", [])) == stage["hypothesis_count"]
        if stage["id"] not in ("root", "quadrant"):
            assert verdict["target"] == source_rows[stage["id"]]["target"]
        entry = {k: stage[k] for k in ("id", "path", "source_path", "type", "hypothesis_count")}
        entry.update(source=expected, argv=argv, cwd=str(OVERLAY), exit_code=result.returncode,
                     seconds=round(duration, 3), stdout=identity(result.stdout), stderr=identity(result.stderr),
                     verdict=verdict)
        report["stages"].append(entry)
        output.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"stage": stage["id"], "exit_code": result.returncode,
                          "ok": verdict.get("ok"), "errors": verdict.get("errors"),
                          "seconds": round(duration, 3)}), flush=True)
    for row in inputs:
        assert identity((OVERLAY / row["path"]).read_bytes()) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    for entry in report["stages"]:
        assert identity((OVERLAY / entry["path"]).read_bytes()) == entry["source"]
        assert identity((REPO / entry["source_path"]).read_bytes()) == entry["source"]
    accepted = all(r["exit_code"] == 0 and r["verdict"].get("ok") is True and r["verdict"].get("errors") == []
                   and r["stderr"]["bytes"] == 0 for r in report["stages"])
    report.update(status="CURRENT_STATIC_LINT_PASS" if accepted else "CURRENT_STATIC_LINT_FAILED",
                  completed_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  all_input_and_candidate_hashes_unchanged=True,
                  limitation="Static lint only; exact stock elaboration, compiler and fresh-kernel verification remain required.")
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(output), "report_identity": identity(output.read_bytes())}), flush=True)
    return 0 if accepted else 1


if __name__ == "__main__":
    raise SystemExit(main())
