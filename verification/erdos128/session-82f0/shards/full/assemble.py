#!/usr/bin/env python3
"""Strict final imports and full D1 assembly from all16 authenticated shards.

The original support runner is not changed.  This isolated driver imports only
authenticated, byte-identical shard objects and compiles a fresh literal guard.
The whole donor and four-row interfaces are checked by an independent literal
guard; this remains separate from any registered stock verdict.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import (DIAGNOSTIC, HARNESS, RESERVED, binding, bound, byte_binding,
                     authenticate_materialization, check_axioms, file_at, github_identity, import_bundles,
                     module_path, read_json, require, require_binding,
                     runtime_identity, safe_path, validate_plan, validate_request)
from common import Recorder, utc, write_json


def immutable_control(repo, identity, path):
    path = Path(path).resolve()
    require(path.is_relative_to(repo), "Control file is outside the control checkout")
    rel = path.relative_to(repo).as_posix()
    safe_path(rel)
    actual = subprocess.check_output(["git", "show", identity["control_commit"] + ":" + rel], cwd=repo)
    require(actual == path.read_bytes(), "Working control file differs from the immutable workflow commit")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--plan", required=True)
    parser.add_argument("--runtime", required=True)
    parser.add_argument("--materialization", required=True)
    parser.add_argument("--bundles", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    identity = github_identity()
    plan_path = immutable_control(repo, identity, args.plan)
    plan = validate_plan(read_json(plan_path))
    request_path = immutable_control(repo, identity, file_at(repo, plan["assembly"]["request"]["path"]))
    require_binding(request_path, plan["assembly"]["request"])
    request = read_json(request_path)
    names = validate_request(plan, plan["assembly"], request, assembly=True)
    runtime_path = Path(args.runtime).resolve()
    runtime = read_json(runtime_path)
    runtime_key = runtime_identity(runtime)
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    result = {"schema_version": 1, "kind": "E128_FULL_D1_MODULAR_REPLAY",
              "status": "running", "started_at_utc": utc(), "identity": identity,
              "plan": binding(plan_path), "request": binding(request_path),
              "runtime": binding(runtime_path), "source_commit": plan["source_commit"],
              "registered_stock_verdict": None, "whole_domain_binding": True, "full_donor_asserted": False,
              "scope": "Original full SparseOn true ImageRegion3 donor at2/5 and exact four support rows, with every branch discharged; no additional independent-set bound and no registered stock verdict.",
              "sources": [], "objects": [], "stages": []}
    for path, dest in ((plan_path, "plan.json"), (request_path, "request.json"), (runtime_path, "runtime.json")):
        (rec.root / dest).write_bytes(path.read_bytes())
    try:
        result["source_materialization"] = authenticate_materialization(args.materialization, plan, identity)
        bundle_root = Path(args.bundles).resolve()
        expected_dirs = {f"{part}-{shard}" for shard in [s["id"] for s in plan["shards"]] for part in ("receipt", "objects")}
        require({p.name for p in bundle_root.iterdir()} == expected_dirs, "Wrong artifact-directory set")
        inputs = {s: (bundle_root / ("receipt-" + s), bundle_root / ("objects-" + s))
                  for s in [x["id"] for x in plan["shards"]]}
        imports = import_bundles(plan_path, inputs, build, identity)
        require(imports["runtime_identity"] == runtime_key, "Assembly runtime differs from shard runtime closure")
        result["imports"] = imports
        write_json(rec.root / "import-authentication.json", imports)
        compiler, checker = Path(runtime["compiler"]), Path(runtime["checker"])
        for binary in (compiler, checker):
            require_binding(binary, runtime["binaries"][binary.name])
        env = dict(os.environ)
        env.update(runtime["vars"])
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        _, version, _ = rec.run("compiler-version", [compiler, "--version"], cwd=build, env=env)
        require(read_json(HARNESS / "pins.json")["compiler_commit"].encode() in version and b"4.33.1" in version,
                "Actual compiler identity changed")
        _, host, _ = rec.run("control-commit", ["git", "rev-parse", "HEAD"], cwd=repo)
        require(host.decode().strip() == identity["control_commit"], "Control checkout moved")
        _, source, _ = rec.run("source-commit", ["git", "rev-parse", plan["source_commit"] + "^{commit}"], cwd=repo)
        require(source.decode().strip() == plan["source_commit"], "Immutable source resolution changed")
        for index, entry in enumerate(request["modules"] + request.get("data", [])):
            _, raw, _ = rec.run(f"source-{index:03d}", ["git", "show", plan["source_commit"] + ":" + entry["path"]],
                               cwd=repo, timeout=60)
            require(byte_binding(raw) == bound(entry), "Immutable assembly source binding mismatch")
            dest = build / module_path(entry["module"], ".lean") if "module" in entry else rec.root / "inputs" / entry["path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            result["sources"].append({"path": entry["path"], "snapshot": dest.relative_to(rec.root).as_posix(), **binding(dest)})
        contract = request["contract"]
        contract_path = build / module_path(contract["module"], ".lean")
        contract_path.parent.mkdir(parents=True, exist_ok=True)
        contract_path.write_bytes(contract["content"].encode())
        require_binding(contract_path, contract)
        result["contract"] = {"module": contract["module"], **binding(contract_path)}
        compile_timeout = request.get("compile_timeout_seconds", 1800)
        kernel_timeout = request.get("kernel_timeout_seconds", 1800)
        new_modules = names + [contract["module"]]
        for name in new_modules:
            obj = build / module_path(name)
            require(not obj.exists(), "New assembly would overwrite an imported object")
            _, stdout, stderr = rec.run("compile-" + name,
                [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", module_path(name), module_path(name, ".lean")],
                cwd=build, env=env, timeout=compile_timeout)
            require(not DIAGNOSTIC.search(stdout + stderr), "Forbidden strict assembly diagnostic")
            require(obj.is_file() and obj.stat().st_size > 0, "Compiler produced no assembly object")
            result["objects"].append({"module": name, **binding(obj)})
            result["stages"].append({"kind": "strict_compile", "module": name, "command_index": len(rec.commands) - 1, "exit": 0})
            rec.run("kernel-" + name, [checker, "--verbose", name], cwd=build, env=env, timeout=kernel_timeout)
            result["stages"].append({"kind": "fresh_kernel", "module": name, "command_index": len(rec.commands) - 1, "exit": 0})
            write_json(rec.root / "progress.json", result)
        audit_names = request["theorems"] + ["E128Expected82f0.exact_type"]
        audit_modules = plan["assembly"]["imported_modules"] + new_modules
        require("E128AxiomAudit82f0" not in audit_modules, "Reserved audit collision")
        audit_path = build / "E128AxiomAudit82f0.lean"
        audit = "".join("import " + n + "\n" for n in audit_modules)
        audit += "\n".join("#print axioms " + n for n in audit_names) + "\n"
        audit_path.write_bytes(audit.encode())
        _, stdout, stderr = rec.run("named-axioms",
            [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", audit_path.name],
            cwd=build, env=env, timeout=compile_timeout)
        # Parse the fresh stream independently before recording an accepted result.
        output = (stdout + stderr).decode("utf8", errors="strict")
        named = {}
        for name in audit_names:
            found = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
            if found:
                named[name] = sorted({x.strip() for x in found.group(1).split(",") if x.strip()})
            elif re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", output):
                named[name] = []
        check_axioms(stdout + stderr, audit_names, named)
        # Imported objects must retain their exact checked bytes throughout the run.
        for entry in imports["objects"]:
            require_binding(file_at(build, module_path(entry["module"])), entry)
        result.update(status="passed", named_axioms=named, audit_source=binding(audit_path), full_donor_asserted=True,
                      interpretation="All1694 exact source-bound leaf objects and58 final modules passed strict/fresh-kernel gates with the independent complete donor/four-row contract; no registered stock result is asserted.")
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    print(result.get("error", "E128_FULL_D1_MODULAR_REPLAY_PASSED"), flush=True)
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
