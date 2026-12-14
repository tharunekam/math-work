#!/usr/bin/env python3
"""Independently run unchanged cbfc static lint in an isolated Group768 overlay."""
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
OVERLAY = REPO.parent / "audit/group768-current-lint-8738/overlay"
RECEIPTS = HERE / "current-lint"
PIN = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
MANIFEST_SHA = "323866ad5c3a439e382808d802fc2b491fa7f8950dc012598becc99b7d740ec1"
BASE_REQUEST_SHA = "69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def save(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, "Existing overlay differs: " + str(path)
    else:
        path.write_bytes(raw)


def main():
    manifest_raw = (HERE.parent / "source-manifest.json").read_bytes()
    assert identity(manifest_raw)["sha256"] == MANIFEST_SHA
    manifest = json.loads(manifest_raw)
    base_raw = (HERE.parents[1] / "group256/gate/rebound/request.json").read_bytes()
    assert identity(base_raw)["sha256"] == BASE_REQUEST_SHA
    base = json.loads(base_raw)
    RECEIPTS.mkdir(parents=True, exist_ok=True)
    inputs = []
    upstream_paths = ["tools/lint.py", "data/catalog.json", "data/extra.json", "data/extra2.json",
                      "data/extra3.json.gz", "data/placeholders.json"]
    upstream_paths += [r["path"] for r in base["canonical"]]
    canonical_pins = {r["path"]: r for r in base["canonical"]}
    for path in upstream_paths:
        raw = subprocess.check_output(["git", "-C", str(OMA), "show", PIN + ":" + path])
        actual = identity(raw)
        if path in canonical_pins:
            assert actual == {k: canonical_pins[path][k] for k in actual}
        save(OVERLAY / path, raw)
        inputs.append({"path": path, **actual})
    source_rows = {r["id"]: r for r in manifest["written_sources"]}
    assert len(manifest["read_only_prerequisites"]) == 2
    root = manifest["read_only_prerequisites"][0]
    peer_review_raw = (HERE / "peer-quadrant/review.json").read_bytes()
    assert identity(peer_review_raw)["sha256"] == "ff4801419c2308d00463b07268ea6b080403821a38b34740d524554360e2dd83"
    peer_review = json.loads(peer_review_raw)
    assert peer_review["source_manifest"] == identity(manifest_raw)
    assert peer_review["status"] == "PEER_QUADRANT_SOURCE_REVIEW_PASS_CURRENT_LINT_PENDING"
    peer = peer_review["source"]
    stages = [{"id": "root", "path": base["stages"][0]["path"], "source_path": root["path"],
               "source": root, "type": "reduction", "hypothesis_count": 4,
               "target": base["stages"][0]["expected"]["target"]},
              {"id": "quadrant", "path": peer_review["upstream_path"], "source_path": peer["path"],
               "source": peer, "type": "reduction", "hypothesis_count": 2,
               "target": peer_review["target"]}]
    for ident in ["intermediate", "leaf30", "leaf31", "leaf32"]:
        row = source_rows[ident]
        stages.append({"id": ident, "path": row["upstream_path"], "source_path": row["path"],
                       "source": row, "type": "reduction" if ident in ("quadrant", "intermediate") else "step",
                       "hypothesis_count": row["hypothesis_count"], "target": row["target"]})
    assert [s["hypothesis_count"] for s in stages] == [4, 2, 3, 0, 0, 0]
    report = {"status": "RUNNING_STATIC_LINT_ONLY", "upstream_pin": PIN,
              "source_manifest_sha256": MANIFEST_SHA,
              "separate_peer_quadrant_binding": identity(peer_review_raw),
              "actual_peer_source": peer,
              "historical_pending_manifest_preserved": True,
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
        assert verdict["target"] == stage["target"]
        entry = {k: stage[k] for k in ("id", "path", "source_path", "type", "hypothesis_count", "target")}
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
