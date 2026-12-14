#!/usr/bin/env python3
"""Freeze the separate full donor packet. This never activates a workflow or writes Git."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, write_json
from validate import (COMMON, FILES, FINAL_COMPILES, HARNESS, HEX40, KIND, PREFIX, REPOSITORY, SCOPE, SESSION, TOTAL_MODULES,
                      SUPPORT, WORKFLOW, byte_binding, require, source_imports, source_path,
                      validate_request, validate_partitions)

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--active-output", required=True)
    parser.add_argument("--overrides", help="Committed owned JSON list of explicit deferred/aggregate replacements")
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    require(bool(HEX40.fullmatch(args.source_commit)), "Use a full immutable source commit")
    def git(*argv):
        return subprocess.check_output(["git", "-C", str(repo), *argv])
    def frozen(path):
        return git("show", args.source_commit + ":" + source_path(path))
    def entry(path, module):
        raw = frozen(path)
        return {"module": module, "path": path, **byte_binding(raw),
                "imports": source_imports(raw.decode(), path)}
    require(git("rev-parse", args.source_commit + "^{commit}").decode().strip() == args.source_commit,
            "Source commit resolution changed")
    geometry = json.loads(frozen(PREFIX + "geometry/source-manifest.json"))
    exceptional = json.loads(frozen(PREFIX + "exceptional/source-manifest.json"))
    support_review = json.loads(frozen(PREFIX + "support/independent-review.json"))
    old_plan = json.loads(frozen(PREFIX + "history/source-plan.json"))
    imports = json.loads(frozen(PREFIX + "history/source-imports.json"))
    geometric_entries = [entry(e["path"], e["module"]) for e in geometry["modules"]]
    # A geometry manifest with stale byte bindings cannot silently name newer source bytes.
    for old, new in zip(geometry["modules"], geometric_entries):
        require(all(old[k] == new[k] for k in ("bytes", "sha256", "git_blob")), "Stale geometry source manifest")
    by_name = {e["module"]: e for e in geometric_entries}
    request = {
        "schema_version": 1, "kind": KIND, "repair_scope": SCOPE, "session_id": SESSION,
        "repository": REPOSITORY, "workflow": WORKFLOW,
        "source_commit": args.source_commit,
        "source_tree": git("rev-parse", args.source_commit + "^{tree}").decode().strip(),
        "registered_stock_verdict": None, "mathlib_modules": ["Mathlib"],
        "compile_timeout_seconds": 1800, "kernel_timeout_seconds": 1800,
        "common_sources": [by_name[m] for m in COMMON],
        "geometry": [e for e in geometric_entries if e["module"] not in COMMON],
        "geometry_contract": entry(geometry["contract"]["path"], geometry["contract"]["module"]),
        "exceptional": [entry(e["path"], e["module"]) for e in exceptional["modules"]],
        "support": [entry("lemmas/E128Session3kmy/Support/" + m + ".lean", m) for m in SUPPORT],
        "theorems": geometry["theorems"] + exceptional["theorems"] + support_review["named_axiom_targets"],
        "common_reuse": json.loads(frozen(PREFIX + "history/common-reuse.json")),
        "ordinary_reuse": json.loads(frozen(PREFIX + "history/legacy-inputs.json")),
        "source_plan_sha256": byte_binding(frozen(PREFIX + "history/source-plan.json"))["sha256"],
        "workers": json.loads(frozen(HARNESS + "assignments.json"))["workers"],
        "overrides": [], "harness_files": {}, "data": [],
        "interpretation": "Closed original Fin10 sparse-half donor and its selected 59-support lift only. "
                          "The support containment hypothesis remains explicit; no registered H2 or Erdos128 theorem is asserted.",
        "historical_boundaries": {"common_plain_compile_warnings": 6,
            "historical_compile_warnings_as_errors": False,
            "historical_951_old_raw_logs_reauthenticated": False,
            "all_1890_reused_numerical_objects_require_current_independent_kernels": True},
    }
    for name in FILES:
        expected = byte_binding(frozen(HARNESS + name))
        require(binding(HERE / name) == expected, "Local full harness differs from frozen source: " + name)
        request["harness_files"][name] = expected
    request["pins"] = request["harness_files"]["pins.json"]
    data_paths = ["geometry/source-manifest.json", "geometry/source-provenance.json", "exceptional/source-manifest.json",
                  "exceptional/extension-original.py", "exceptional/symmetry-original.json",
                  "support/source-bindings.json", "support/independent-review.json",
                  "history/source-plan.json", "history/source-imports.json", "history/source-index.json",
                  "history/common-reuse.json", "history/legacy-inputs.json",
                  "history/historical-source-object-bindings.json", "history/source-only-safety-review.json",
                  "history/reuse_ordinary.py", "history/historical-job-timings.json"]
    for tail in data_paths:
        path = PREFIX + tail
        request["data"].append({"path": path, **byte_binding(frozen(path))})
    if args.overrides:
        replacements = json.loads(frozen(args.overrides))
        for replacement in replacements:
            new = entry(replacement["path"], replacement["module"])
            require(all(replacement[k] == new[k] for k in ("bytes", "sha256", "git_blob")), "Stale override binding")
            request["overrides"].append(new)
        request["data"].append({"path": args.overrides, **byte_binding(frozen(args.overrides))})
    validate_request(request)
    partitions = validate_partitions(request, old_plan, imports)
    for source, reviewed in zip(request["exceptional"], exceptional["modules"]):
        require(all(source[k] == reviewed[k] for k in ("bytes", "sha256", "git_blob", "imports")),
                "Stale original exceptional source binding")
    for source in request["support"]:
        reviewed = support_review["reviewed_files"][source["module"] + ".lean"]
        require(all(source[k] == reviewed[k] for k in ("bytes", "sha256", "git_blob")), "Stale independent Support review")
    dest = Path(args.output).resolve()
    rel = dest.relative_to(repo).as_posix()
    require(rel.startswith(HARNESS + "requests/"), "Frozen request belongs in full-harness/requests")
    active = Path(args.active_output).resolve()
    require(active.name != "active.json" and ".github" not in active.parts, "Freeze emits only an inert selector")
    dest.parent.mkdir(parents=True, exist_ok=True)
    active.parent.mkdir(parents=True, exist_ok=True)
    write_json(dest, request)
    write_json(active, {"schema_version": 1, "kind": KIND, "repair_scope": SCOPE,
                       "session_id": SESSION, "source_commit": args.source_commit,
                       "request": rel, "request_sha256": binding(dest)["sha256"]})
    print(json.dumps({"source_commit": args.source_commit, "request_sha256": binding(dest)["sha256"],
                      "workers": 16, "unique_reused_numerical_kernels": 1890,
                      "fresh_deferred_compiles": 247, "fresh_final_compiles": FINAL_COMPILES,
                      "unique_checked_modules": TOTAL_MODULES, "named_axiom_targets": len(request["theorems"])}, sort_keys=True))


if __name__ == "__main__":
    main()
