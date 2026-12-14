#!/usr/bin/env python3
"""Freeze reviewed geometry source bytes at one existing commit; never push or activate."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, write_json
from validate import (COMMON_MODULES, HARNESS, HARNESS_FILES, HEX40, KIND, SCOPE, SESSION,
                      byte_binding, source_path, source_tokens, validate_request)

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--draft", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--active-output", required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    if not HEX40.fullmatch(args.source_commit):
        raise ValueError("Use the full immutable source commit")
    def git(*argv):
        return subprocess.check_output(["git", "-C", str(repo), *argv])
    def frozen(path):
        return git("show", args.source_commit + ":" + path)
    if git("rev-parse", args.source_commit + "^{commit}").decode().strip() != args.source_commit:
        raise ValueError("Source commit does not resolve exactly")
    request = json.loads(Path(args.draft).read_bytes())
    request.update(schema_version=1, kind=KIND, repair_scope=SCOPE, session_id=SESSION,
                   source_commit=args.source_commit,
                   source_tree=git("rev-parse", args.source_commit + "^{tree}").decode().strip(),
                   registered_stock_verdict=None, mathlib_modules=["Mathlib"])
    request.setdefault("compile_timeout_seconds", 1800)
    request.setdefault("kernel_timeout_seconds", 1800)
    reuse_path = "verification/erdos128/session-3kmy/history/common-reuse.json"
    reuse_raw = frozen(reuse_path)
    request["common_reuse"] = json.loads(reuse_raw)
    if not any(entry["path"] == reuse_path for entry in request.get("data", [])):
        request.setdefault("data", []).append({"path": reuse_path, **byte_binding(reuse_raw)})
    request["harness_files"] = {}
    for name in HARNESS_FILES:
        expected = byte_binding(frozen(HARNESS + name))
        if binding(HERE / name) != expected:
            raise ValueError("Local harness differs from the frozen source tree: " + name)
        request["harness_files"][name] = expected
    request["pins"] = request["harness_files"]["pins.json"]
    for entry in request["modules"] + request.get("data", []):
        raw = frozen(source_path(entry["path"]))
        observed = byte_binding(raw)
        for key, value in observed.items():
            if entry.get(key) != value:
                raise ValueError("Draft binding mismatch: " + entry["path"] + " / " + key)
        if "module" in entry:
            source_tokens(raw.decode("utf-8"), entry["path"])
    contract = request["contract"]
    raw = contract["content"].encode("utf-8")
    if "path" not in contract:
        raise ValueError("Independent contract needs a committed source path")
    if raw != frozen(source_path(contract["path"])):
        raise ValueError("Independent contract literal differs from the committed source")
    source_tokens(contract["content"], contract["module"])
    validate_request(request)
    destination = Path(args.output).resolve()
    destination.parent.mkdir(parents=True, exist_ok=True)
    rel = destination.relative_to(repo).as_posix()
    if not rel.startswith(HARNESS + "requests/"):
        raise ValueError("Frozen request must be in the isolated requests directory")
    active_path = Path(args.active_output).resolve()
    if active_path.name == "active.json" or ".github" in active_path.parts:
        raise ValueError("Freeze produces a draft selector only; root activates separately")
    write_json(destination, request)
    active_path.parent.mkdir(parents=True, exist_ok=True)
    write_json(active_path, {
        "schema_version": 1, "kind": KIND, "repair_scope": SCOPE, "session_id": SESSION,
        "source_commit": args.source_commit, "request": rel,
        "request_sha256": binding(destination)["sha256"],
    })
    print(json.dumps({"source_commit": args.source_commit, "request": rel,
                      "request_sha256": binding(destination)["sha256"],
                      "strict_compile_and_fresh_kernel_pairs": len(request["modules"]) + 1 - len(COMMON_MODULES),
                      "fresh_kernel_checks": len(request["modules"]) + 1,
                      "imported_common_objects": len(COMMON_MODULES),
                      "named_axiom_targets": len(request["theorems"])}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
