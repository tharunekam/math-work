#!/usr/bin/env python3
"""Run a numerical worker or the final closed-donor assembly using frozen inputs."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import Recorder, binding, require_binding, utc, write_json
from reuse_common import import_common
from reuse_ordinary import import_ordinary
from validate import (BRANCH, COMMON, FILES, FINAL_COMPILES, HARNESS, PREFIX, REPOSITORY, TOTAL_MODULES, WORKFLOW, WORKERS,
                      canonical_digest, require, source_imports, source_tokens,
                      validate_partitions, validate_request)

HERE = Path(__file__).resolve().parent
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir")
DIAGNOSTIC = rb"\b(?:error|warning):|sorryAx|declaration uses .sorry."


def github_identity(env):
    identity = {"repository": env.get("GITHUB_REPOSITORY"), "run_id": env.get("GITHUB_RUN_ID"),
                "run_attempt": env.get("GITHUB_RUN_ATTEMPT"), "control_commit": env.get("GITHUB_SHA"),
                "workflow_ref": env.get("GITHUB_WORKFLOW_REF")}
    require(identity["repository"] == REPOSITORY and env.get("GITHUB_ACTIONS") == "true",
            "This full verification is restricted to the intended hosted repository")
    require(re.fullmatch(r"[1-9][0-9]*", identity["run_id"] or "")
            and re.fullmatch(r"[1-9][0-9]*", identity["run_attempt"] or "")
            and re.fullmatch(r"[a-f0-9]{40}", identity["control_commit"] or ""), "Invalid hosted run identity")
    require(identity["workflow_ref"] == REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
            "Unexpected hosted workflow reference")
    return identity


def runtime_fingerprint(runtime):
    # Absolute installation paths differ between runners; all proof-relevant bytes remain bound.
    return {key: runtime[key] for key in ("schema_version", "status", "pins", "compiler_version",
                                         "package_revisions", "mathlib_root_object", "binaries")}


def object_record(build, module):
    files = {}
    for suffix in SUFFIXES:
        path = build / (module + suffix)
        if path.is_file():
            files[path.name] = binding(path)
    require(module + ".olean" in files and files[module + ".olean"]["bytes"] > 0,
            "Required proof object is absent: " + module)
    return {"module": module, "source": binding(build / (module + ".lean")), "files": files}


def check_kernel(rec, runtime, build, env, module, timeout, label="kernel"):
    command, stdout, stderr = rec.run(label + "-" + module,
        [runtime["checker"], "--verbose", module], cwd=build, env=env, timeout=timeout)
    require(not re.search(rb"\berror:|sorryAx", stdout + stderr), "Kernel diagnostic: " + module)
    return {**object_record(build, module), "kernel_command_index": len(rec.commands) - 1}


def compile_module(rec, runtime, build, env, module, request):
    require(not any((build / (module + suffix)).exists() for suffix in SUFFIXES),
            "Fresh compilation refuses existing objects: " + module)
    record, stdout, stderr = rec.run("compile-" + module,
        [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true",
         "-o", module + ".olean", module + ".lean"], cwd=build, env=env,
        timeout=request["compile_timeout_seconds"])
    require(not re.search(DIAGNOSTIC, stdout + stderr), "Strict compiler diagnostic: " + module)
    compile_index = len(rec.commands) - 1
    checked = check_kernel(rec, runtime, build, env, module, request["kernel_timeout_seconds"])
    checked["compile_command_index"] = compile_index
    return checked


def named_axioms(rec, request, runtime, build, env, modules, pins):
    audit = build / "E128FullAxiomAudit3kmy.lean"
    require(not audit.exists(), "Reserved axiom-audit collision")
    text = "".join("import " + module + "\n" for module in modules)
    text += "\n".join("#print axioms " + name for name in request["theorems"]) + "\n"
    audit.write_bytes(text.encode())
    _, stdout, stderr = rec.run("named-axioms",
        [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", audit.name],
        cwd=build, env=env, timeout=request["compile_timeout_seconds"])
    require(not re.search(DIAGNOSTIC, stdout + stderr), "Fresh axiom-import diagnostic")
    output, axioms = stdout.decode("utf-8"), {}
    for name in request["theorems"]:
        found = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if found:
            actual = {x.strip() for x in found.group(1).split(",") if x.strip()}
        elif re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", output):
            actual = set()
        else:
            raise ValueError("Missing explicit axiom target: " + name)
        require(actual <= set(pins["allowed_axioms"]), "Unapproved axiom dependency: " + name)
        axioms[name] = sorted(actual)
    return {"axioms": axioms, "source": binding(audit), "command_index": len(rec.commands) - 1}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    parser.add_argument("--request", required=True)
    parser.add_argument("--runtime", required=True)
    parser.add_argument("--role", required=True, choices=list(WORKERS) + ["final"])
    parser.add_argument("--workers", help="Verified downloaded same-run receipt/object directory, final only")
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    request_path, runtime_path = Path(args.request).resolve(), Path(args.runtime).resolve()
    request, runtime = json.loads(request_path.read_bytes()), json.loads(runtime_path.read_bytes())
    pins = json.loads((HERE / "pins.json").read_bytes())
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    (rec.root / "request.json").write_bytes(request_path.read_bytes())
    (rec.root / "runtime.json").write_bytes(runtime_path.read_bytes())
    result = {"schema_version": 1, "kind": "E128_FIN10_FULL_RECEIPT", "role": args.role,
              "status": "running", "started_at_utc": utc(), "request": binding(request_path),
              "runtime": binding(runtime_path), "build_directory": str(build), "registered_stock_verdict": None,
              "sources": [], "checked_common": [], "checked_numerical": [], "compiled": []}
    try:
        validate_request(request)
        result["identity"] = github_identity(os.environ)
        result["source_commit"], result["source_tree"] = request["source_commit"], request["source_tree"]
        for name in FILES:
            require_binding(HERE / name, request["harness_files"][name])
        require(runtime["status"] == "prepared" and runtime["pins"] == request["pins"]
                and runtime["package_revisions"] == pins["packages"], "Pinned environment mismatch")
        for name in ("compiler", "checker", "lake"):
            path = Path(runtime[name])
            require_binding(path, runtime["binaries"][path.name])
        result["runtime_fingerprint"] = runtime_fingerprint(runtime)
        result["runtime_fingerprint_sha256"] = canonical_digest(result["runtime_fingerprint"])
        env = {k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_TOKEN")}
        env.update(runtime["vars"])
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        _, version, _ = rec.run("compiler-version", [runtime["compiler"], "--version"], cwd=build, env=env)
        require(version.decode().strip() == runtime["compiler_version"]
                and pins["compiler_commit"] in version.decode(), "Compiler identity changed")
        _, head, _ = rec.run("host-commit", ["git", "rev-parse", "HEAD"], cwd=repo)
        require(head.decode().strip() == result["identity"]["control_commit"], "Checkout differs from current event")
        for kind in ("commit", "tree"):
            _, raw, _ = rec.run("source-" + kind, ["git", "rev-parse", request["source_commit"] + "^{" + kind + "}"], cwd=repo)
            require(raw.decode().strip() == request["source_" + kind], "Frozen source resolution changed")
        owned = request["common_sources"] + request["geometry"] + [request["geometry_contract"]] + request["exceptional"] + request["support"]
        for i, entry in enumerate(owned + request["data"]):
            _, raw, _ = rec.run(f"source-{i:03d}", ["git", "show", request["source_commit"] + ":" + entry["path"]],
                               cwd=repo, timeout=60)
            dest = build / (entry["module"] + ".lean") if "module" in entry else rec.root / "inputs" / entry["path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            require_binding(dest, entry)
            if "module" in entry:
                require(source_imports(raw.decode(), entry["module"]) == entry["imports"], "Owned import map changed")
            result["sources"].append({"path": entry["path"], "snapshot": dest.relative_to(rec.root).as_posix(), **binding(dest)})
        frozen_inputs = rec.root / "inputs" / PREFIX
        plan_path = frozen_inputs / "history/source-plan.json"
        plan = json.loads(plan_path.read_bytes())
        imports = json.loads((frozen_inputs / "history/source-imports.json").read_bytes())
        require(binding(plan_path)["sha256"] == request["source_plan_sha256"], "Frozen original source-plan hash")
        require(json.loads((frozen_inputs / "history/common-reuse.json").read_bytes()) == request["common_reuse"]
                and json.loads((frozen_inputs / "history/legacy-inputs.json").read_bytes()) == request["ordinary_reuse"],
                "Inline historical provenance differs from frozen source")
        partitions = validate_partitions(request, plan, imports)
        result["common_reuse"] = import_common(request, repo, build, rec.root, os.environ)
        require(result["common_reuse"]["modules"] == list(COMMON), "Common importer returned a different order")
        legacy = import_ordinary(request, repo, build, rec.root, os.environ)
        result["ordinary_reuse"] = legacy
        require(legacy["modules"] == partitions["numerical"]
                and legacy["deferred_modules"] == partitions["deferred"]
                and legacy["aggregate_modules"] == partitions["aggregate"], "Imported source partitions changed")
        require(json.loads((rec.root / "legacy-numerical/source-imports.json").read_bytes()) == imports,
                "Authenticated source import map differs from frozen review")
        require((rec.root / "legacy-numerical/source-plan-original.json").read_bytes() == plan_path.read_bytes(),
                "Authenticated source plan differs from frozen bytes")
        for module, expected_sha in plan["sources"].items():
            src = build / (module + ".lean")
            require(binding(src)["sha256"] == expected_sha, "Original source byte identity: " + module)
            require(source_imports(src.read_text(), module) == imports[module], "Original source import identity: " + module)
        # Reused objects always see the exact old common basis. Overrides are restricted to fresh descendants.
        basis = {m: object_record(build, m) for m in list(COMMON) + partitions["numerical"]}
        result["legacy_basis_sha256"] = canonical_digest(basis)
        write_json(rec.root / "legacy-basis.json", basis)
        for i, entry in enumerate(request.get("overrides", [])):
            module = entry["module"]
            original = rec.root / "original-overridden" / (module + ".lean")
            original.parent.mkdir(exist_ok=True)
            original.write_bytes((build / original.name).read_bytes())
            _, raw, _ = rec.run(f"override-{i:03d}", ["git", "show", request["source_commit"] + ":" + entry["path"]],
                               cwd=repo, timeout=60)
            dest = build / (module + ".lean")
            dest.write_bytes(raw)
            require_binding(dest, entry)
            require(source_imports(raw.decode(), module) == entry["imports"], "Override import identity")
        for module in COMMON:
            result["checked_common"].append(check_kernel(rec, runtime, build, env, module,
                request["kernel_timeout_seconds"], "kernel-common"))
            write_json(rec.root / "progress.json", result)
        if args.role != "final":
            require(args.workers is None, "Numerical workers cannot consume another worker's outputs")
            worker = next(w for w in request["workers"] if w["id"] == args.role)
            # Expose fresh-source elaboration/linter failures before the numerical replay.
            # Full acceptance still requires every independent kernel below.
            for module in worker["deferred"]:
                result["compiled"].append(compile_module(rec, runtime, build, env, module, request))
                write_json(rec.root / "progress.json", result)
            for module in worker["numerical"]:
                result["checked_numerical"].append(check_kernel(rec, runtime, build, env, module,
                    request["kernel_timeout_seconds"], "kernel-numerical"))
                write_json(rec.root / "progress.json", result)
            result["scope"] = "Disjoint reused numerical kernel checks and complete fresh deferred components only"
            result["status"] = "passed"
        else:
            require(args.workers is not None, "Final assembly requires all sixteen same-run worker bundles")
            from join import join_workers
            result["joined_workers"] = join_workers(request, result, runtime, build, Path(args.workers), rec.root)
            final_modules = [e["module"] for e in request["geometry"]]
            final_modules += [request["geometry_contract"]["module"]]
            final_modules += [e["module"] for e in request["exceptional"]] + partitions["aggregate"]
            final_modules += [e["module"] for e in request["support"]]
            require(len(final_modules) == len(set(final_modules)) == FINAL_COMPILES, "Exact fresh final compile coverage")
            for module in final_modules:
                result["compiled"].append(compile_module(rec, runtime, build, env, module, request))
                write_json(rec.root / "progress.json", result)
            all_modules = list(COMMON) + partitions["numerical"] + partitions["deferred"] + final_modules
            require(len(all_modules) == len(set(all_modules)) == TOTAL_MODULES, "Exact final independent coverage")
            result["named_axioms"] = named_axioms(rec, request, runtime, build, env, all_modules, pins)
            result["scope"] = request["interpretation"]
            result["closed_fin10_donor"] = "proved"
            result["selected_59_support_endpoint"] = "proved_with_original_support_hypothesis"
            result["unique_checked_modules"] = TOTAL_MODULES
            result["status"] = "passed"
        require({m: object_record(build, m) for m in list(COMMON) + partitions["numerical"]} == basis,
                "Authenticated common/numerical source-object basis changed during verification")
        for checked in result["compiled"]:
            require(object_record(build, checked["module"]) == {k: checked[k] for k in ("module", "source", "files")},
                    "Newly compiled source/object changed during later verification")
        if args.role == "final":
            for name, expected in result["joined_workers"]["imported_object_files"].items():
                require_binding(build / name, expected)
        result["legacy_basis_unchanged_at_completion"] = True
        result["historical_boundaries"] = request["historical_boundaries"]
        result["current_kernel_checks"] = len(result["checked_common"]) + len(result["checked_numerical"]) + len(result["compiled"])
        result["strict_compile_count"] = len(result["compiled"])
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed":
        print(result["error"], file=sys.stderr)
        return 1
    print("E128_FIN10_FULL_" + args.role.upper() + "_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
