#!/usr/bin/env python3
"""Preserve small raw receipts separately from newly compiled proof objects."""
import argparse
import json
import os
from pathlib import Path
import sys
import tarfile
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, utc, write_json
from validate import require, safe_path


def context(verdict):
    return {key: verdict.get(key) for key in (
        "kind", "role", "status", "identity", "request", "source_commit", "source_tree",
        "runtime_fingerprint_sha256", "legacy_basis_sha256")}


def package(destination, archive_name, members, verdict, part):
    destination.mkdir(parents=True, exist_ok=False)
    archive = destination / archive_name
    files = {}
    with tarfile.open(archive, "w:gz", compresslevel=6, format=tarfile.PAX_FORMAT) as out:
        for name, path in sorted(members.items()):
            safe_path(name)
            require(path.is_file() and not path.is_symlink(), "Bundle contains a nonregular file")
            files[name] = binding(path)
            out.add(path, arcname=name, recursive=False)
    manifest = {"schema_version": 1, "kind": "E128_FIN10_FULL_BUNDLE", "part": part,
                "context": context(verdict), "created_at_utc": utc(),
                "archive": {"path": archive_name, **binding(archive)}, "files": files}
    if part == "objects":
        manifest["object_modules"] = verdict["compiled"]
    write_json(destination / "manifest.json", manifest)
    return manifest


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--evidence", required=True)
    parser.add_argument("--environment", required=True)
    parser.add_argument("--role", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    evidence, environment, out = Path(args.evidence).resolve(), Path(args.environment).resolve(), Path(args.output).resolve()
    out.mkdir(parents=True, exist_ok=False)
    verdict_path = evidence / "verdict.json"
    if verdict_path.is_file():
        verdict = json.loads(verdict_path.read_bytes())
    else:
        # Even failures during source binding or environment preparation have a diagnostic artifact.
        verdict = {"kind": "E128_FIN10_FULL_RECEIPT", "role": args.role, "status": "failed",
                   "error": "Verification did not produce a verdict; inspect preserved environment/binding evidence",
                   "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                   "control_commit": os.environ.get("GITHUB_SHA"), "registered_stock_verdict": None}
        verdict_path = out / "pre-verification-failure.json"
        write_json(verdict_path, verdict)
    require(verdict["role"] == args.role, "Wrong bundle role")
    members = {"proof/verdict.json": verdict_path}
    if evidence.exists():
        for path in evidence.rglob("*"):
            if not path.is_file():
                continue
            rel = path.relative_to(evidence)
            if rel.parts[0] in ("objects", "worker-object-imports", "joined-worker-receipts") or "archives" in rel.parts or path.suffix == ".zip":
                continue
            if rel.as_posix() in ("progress.json", "SHA256SUMS"):
                continue
            members["proof/" + rel.as_posix()] = path
    if environment.exists():
        for path in environment.rglob("*"):
            if path.is_file():
                members["environment/" + path.relative_to(environment).as_posix()] = path
    receipt = package(out / "receipt", "evidence.tar.gz", members, verdict, "receipt")
    summary = {"schema_version": 1, "role": args.role, "status": verdict["status"],
               "identity": verdict.get("identity"), "source_commit": verdict.get("source_commit"),
               "request": verdict.get("request"), "runtime_fingerprint_sha256": verdict.get("runtime_fingerprint_sha256"),
               "current_kernel_checks": verdict.get("current_kernel_checks"),
               "strict_compile_count": verdict.get("strict_compile_count"),
               "registered_stock_verdict": None, "error": verdict.get("error"),
               "historical_boundaries": verdict.get("historical_boundaries"),
               "scope": verdict.get("scope"), "receipt_manifest": binding(out / "receipt/manifest.json")}
    # summary.json is intentionally outside the two-member transport bundle, for immediate human review.
    write_json(out / "summary.json", summary)
    if verdict["status"] == "passed":
        objects = {}
        for record in verdict["compiled"]:
            for name, expected in record["files"].items():
                path = evidence / "objects" / name
                require(binding(path) == expected, "Compiled object changed before packaging")
                require(name not in objects, "Duplicate newly compiled object")
                objects[name] = path
        package(out / "objects", "objects.tar.gz", objects, verdict, "objects")
    print(json.dumps({"status": verdict["status"], "role": args.role,
                      "receipt_archive_bytes": receipt["archive"]["bytes"],
                      "objects_packaged": verdict["status"] == "passed"}, sort_keys=True))


if __name__ == "__main__":
    main()
