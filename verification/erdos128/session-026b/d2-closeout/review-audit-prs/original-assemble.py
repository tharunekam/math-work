#!/usr/bin/env python3
"""Strict full original D2 assembly using independently authenticated same-run shard objects.

Derived from unchanged session46fb harness/run.py. All runtime/source/strict/JSON
axiom gates are retained. Only exact already checked imports skip recompilation;
every new semantic group, root, and literal guard receives both compiler gates.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import time
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import (validate_plan, validate_request as validate_plan_request, github_identity,
                     import_bundles, authenticate_materialization, authenticate_download, runtime_identity,
                     HARNESS, require)
sys.path.insert(0, str(HARNESS))
from common import Recorder, binding, clean_environment, require_binding, utc, write_json
from schema import HERE, byte_binding, source_gate, validate_request


def axiom_reports(raw, audit_name, expected_lines, allowed):
    """Use only actual Lean JSON information messages on the requested #print lines."""
    messages = []
    for line in raw.decode("utf-8", errors="strict").splitlines():
        if line.strip():
            value = json.loads(line)
            if not isinstance(value, dict) or value.get("severity") in {"error", "warning"}:
                raise ValueError("Invalid or unsuccessful Lean audit message")
            messages.append(value)
    reports = {}
    for name, line_number in expected_lines.items():
        found = [m for m in messages if m.get("severity") == "information"
                 and Path(m.get("fileName", "")).name == audit_name
                 and m.get("pos", {}).get("line") == line_number]
        if len(found) != 1:
            raise ValueError("Missing or duplicate position-bound axiom report: " + name)
        text = found[0].get("data", "").strip()
        match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
        if match:
            axioms = {x.strip() for x in match.group(1).split(",") if x.strip()}
        elif text == "'" + name + "' does not depend on any axioms":
            axioms = set()
        else:
            raise ValueError("Unexpected named axiom report: " + name)
        if not axioms <= set(allowed):
            raise ValueError("Unapproved axiom dependencies: " + name + " " + repr(sorted(axioms)))
        reports[name] = sorted(axioms)
    return reports


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repository", required=True, type=Path)
    p.add_argument("--request", required=True, type=Path)
    p.add_argument("--runtime", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    for name in ("plan", "bundles", "materialization", "artifact-index", "download-report"):
        p.add_argument("--" + name, required=True, type=Path)
    args = p.parse_args()
    repo, request_path, runtime_path = [x.resolve() for x in (args.repository, args.request, args.runtime)]
    rec = Recorder(args.output)
    build, temporary = rec.root / "objects", rec.root / "tmp"
    build.mkdir()
    temporary.mkdir()
    result = {
        "schema_version": 1, "session_id": "sess-20261214-0605-46fb", "status": "running",
        "registered_stock_verdict": None, "full_Erdos128_proved": False,
        "started_at_utc": utc(), "github_run": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_sha": os.environ.get("GITHUB_SHA"), "sources": [], "objects": [], "stages": [],
    }
    try:
        request = json.loads(request_path.read_bytes())
        runtime = json.loads(runtime_path.read_bytes())
        pins = json.loads((HERE / "pins.json").read_bytes())
        validate_request(request)
        identity = github_identity()
        plan_path = args.plan.resolve()
        plan = validate_plan(json.loads(plan_path.read_bytes()))
        require_binding(request_path, plan["assembly"]["request"])
        validate_plan_request(plan, plan["assembly"], request, assembly=True)
        (rec.root / "plan.json").write_bytes(plan_path.read_bytes())
        result.update(kind="E128_D2_FULL_ASSEMBLY", plan=binding(plan_path), identity=identity,
                      whole_domain_binding=True, full_D2_donor_proved=False,
                      original_d2_donor_verified=False, retained_seed_path=plan["seed_path"])
        deadline = time.monotonic() + request["total_timeout_seconds"]

        def invoke(label, argv, cwd, *, env=None, timeout=60):
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("Overall verification budget exhausted before " + label)
            return rec.run(label, argv, cwd=cwd, env=env,
                           timeout=min(timeout, max(1, int(remaining))))

        for src, name in [(request_path, "request.json"), (runtime_path, "runtime.json")]:
            (rec.root / name).write_bytes(src.read_bytes())
        result.update(request=binding(request_path), runtime=binding(runtime_path),
                      mode=request["spec"]["mode"], source_commit=request["source_commit"],
                      source_tree=request["source_tree"], pins=binding(HERE / "pins.json"),
                      original_inputs=binding(HERE / "originals.json"))
        (rec.root / "pins.json").write_bytes((HERE / "pins.json").read_bytes())
        (rec.root / "originals.json").write_bytes((HERE / "originals.json").read_bytes())
        if "dependency_profile" in request:
            result.update(dependency_profile=request["dependency_profile"],
                          compact14_inputs=request["compact14_inputs"],
                          borrowed_theorems=request["borrowed_theorems"])
            (rec.root / "compact14.json").write_bytes((HERE / "compact14.json").read_bytes())
        if runtime.get("status") != "prepared" or runtime["pins"] != request["pins"]:
            raise ValueError("Runtime does not match the reviewed request")
        if runtime["package_revisions"] != pins["packages"]:
            raise ValueError("Runtime package pins differ")
        if runtime.get("authenticated_release") != {
                "verified_by_bootstrap": True, "archive_sha256": pins["lean_release_sha256"]}:
            raise ValueError("An authenticated official-release bootstrap receipt is required")
        compiler, checker, lake = [Path(runtime[k]).resolve() for k in ("compiler", "checker", "lake")]
        if len({x.parent for x in (compiler, checker, lake)}) != 1:
            raise ValueError("Compiler, checker and Lake are not from one toolchain")
        for binary in (compiler, checker, lake):
            require_binding(binary, runtime["binaries"][binary.name])
        formal = Path(runtime["formal_directory"]).resolve()
        bare_env = clean_environment(compiler.parent.parent, temporary=temporary)
        _, raw_path, _ = invoke("genuine-lake-path", [lake, "env", "printenv", "LEAN_PATH"],
                                 formal, env=bare_env, timeout=120)
        actual_path = os.pathsep.join([str(formal)] + [str((formal / x).resolve())
                       for x in raw_path.decode().strip().split(os.pathsep) if x])
        if actual_path != runtime["vars"]["LEAN_PATH"]:
            raise ValueError("The genuine pinned Lake import path changed")
        env = clean_environment(compiler.parent.parent, str(build) + os.pathsep + actual_path, temporary)
        write_json(rec.root / "controlled-environment.json", {k: v for k, v in env.items() if k != "HOME"})
        _, version, _ = invoke("compiler-version", [compiler, "--version"], build, env=env)
        if pins["compiler_commit"] not in version.decode() or "4.33.1" not in version.decode():
            raise ValueError("Compiler identity changed")
        _, source, _ = invoke("source-commit", ["git", "rev-parse", request["source_commit"] + "^{commit}"], repo)
        _, tree, _ = invoke("source-tree", ["git", "rev-parse", request["source_commit"] + "^{tree}"], repo)
        if source.decode().strip() != request["source_commit"] or tree.decode().strip() != request["source_tree"]:
            raise ValueError("Frozen source commit/tree mismatch")
        _, host, _ = invoke("harness-commit", ["git", "rev-parse", "HEAD"], repo)
        result["harness_commit"] = host.decode().strip()
        if os.environ.get("GITHUB_SHA") and result["harness_commit"] != os.environ["GITHUB_SHA"]:
            raise ValueError("Harness checkout is not the activated GitHub commit")

        def runtime_snapshot(label):
            _, head, _ = invoke(label + "-formal-head", ["git", "rev-parse", "HEAD"], formal, env=bare_env)
            if head.decode().strip() != pins["formal_commit"]:
                raise ValueError("Formal Conjectures revision changed")
            for name, directory in [("formal", formal)] + [(n, formal / ".lake/packages" / n) for n in pins["packages"]]:
                if name != "formal":
                    _, head, _ = invoke(label + "-" + name + "-head", ["git", "rev-parse", "HEAD"], directory, env=bare_env)
                    if head.decode().strip() != pins["packages"][name]:
                        raise ValueError("Package revision changed: " + name)
                _, changed, _ = invoke(label + "-" + name + "-clean",
                    ["git", "status", "--porcelain", "--untracked-files=no"], directory, env=bare_env)
                if changed.strip():
                    raise ValueError("Modified tracked runtime sources: " + name)
            require_binding(formal / "lake-manifest.json", runtime["formal_manifest"])
            require_binding(formal / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean",
                            runtime["mathlib_root_object"])
            for binary in (compiler, checker, lake):
                require_binding(binary, runtime["binaries"][binary.name])
            return {"formal_commit": pins["formal_commit"], "packages": pins["packages"],
                    "manifest": runtime["formal_manifest"], "binaries": runtime["binaries"]}

        for label, path in (("plan", plan_path), ("request", request_path)):
            require(path.is_relative_to(repo), "Control file outside checkout")
            _, frozen, _ = invoke("activation-" + label,
                ["git", "show", identity["control_commit"] + ":" + path.relative_to(repo).as_posix()], repo, timeout=120)
            require(frozen == path.read_bytes(), "Control file differs from activation commit")
        before = runtime_snapshot("before")
        write_json(rec.root / "runtime-before.json", before)
        source_auth = authenticate_materialization(args.materialization, plan, identity)
        download_auth = authenticate_download(args.artifact_index, args.download_report, args.bundles, plan, identity)
        for src, name in ((args.artifact_index, "artifact-index.json"), (args.download_report, "download-report.json")):
            (rec.root / name).write_bytes(src.read_bytes())
        bundles = {s["id"]: (args.bundles / ("receipt-" + s["id"]), args.bundles / ("objects-" + s["id"]))
                   for s in plan["shards"]}
        imports = import_bundles(plan_path, bundles, build, identity)
        require(imports["runtime_identity"] == runtime_identity(runtime), "Final/shard runtime closures differ")
        result.update(source_materialization=source_auth, download_authentication=download_auth, imports=imports)
        write_json(rec.root / "import-authentication.json", imports)
        imported_objects = {x["module"]: x for x in imports["objects"]}
        available, source_paths, data_bytes = set(), [], {}
        for index, entry in enumerate(request["modules"] + request["data"]):
            _, data, _ = invoke(f"source-{index:04d}", ["git", "show",
                                request["source_commit"] + ":" + entry["path"]], repo, timeout=120)
            if any(byte_binding(data)[k] != entry[k] for k in ("bytes", "sha256", "git_blob")):
                raise ValueError("Source bytes differ from frozen request: " + entry["path"])
            if "module" in entry:
                module = entry["module"]
                if index >= 4:
                    source_gate(data, available, entry["path"])
                dest = build / (module.replace(".", "/") + ".lean")
                available.add(module)
            else:
                dest = rec.root / "inputs" / entry["path"]
                data_bytes[entry["path"]] = data
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            source_paths.append((dest, entry))
            result["sources"].append({"path": entry["path"], "snapshot": str(dest.relative_to(rec.root)), **binding(dest)})
        if json.loads(data_bytes[request["spec_path"]]) != request["spec"]:
            raise ValueError("Request specification is not the committed source specification")
        contract = request["contract"]
        if request["spec"]["mode"] == "support_lemma":
            if data_bytes[request["spec"]["contract_path"]].decode() != contract["content"]:
                raise ValueError("Support contract differs from its immutable independent source")
        contract_path = build / (contract["module"] + ".lean")
        contract_path.write_text(contract["content"], encoding="utf-8")
        require_binding(contract_path, contract)
        all_modules = [m["module"] for m in request["modules"]] + [contract["module"]]
        for module in all_modules:
            stem = module.replace(".", "/")
            src, obj = build / (stem + ".lean"), build / (stem + ".olean")
            if module in imported_objects:
                require_binding(obj, imported_objects[module])
                result["objects"].append({"module": module, **binding(obj)})
                continue
            require(not obj.exists(), "New assembly module would overwrite an import")
            _, stdout, stderr = invoke("compile-" + module,
                [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                 "-o", obj.relative_to(build), src.relative_to(build)], build, env=env,
                timeout=request["compile_timeout_seconds"])
            if re.search(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.", stdout + stderr):
                raise ValueError("Forbidden compiler diagnostic in " + module)
            if not obj.is_file() or not obj.stat().st_size:
                raise ValueError("Compiler produced no object for " + module)
            result["objects"].append({"module": module, **binding(obj)})
            result["stages"].append({"kind": "strict_compile", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            invoke("kernel-" + module, [checker, "--verbose", module], build, env=env,
                   timeout=request["kernel_timeout_seconds"])
            result["stages"].append({"kind": "fresh_kernel", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            write_json(rec.root / "progress.json", result)
        audit_names = request.get("borrowed_theorems", []) + request["theorems"] + contract["theorems"]
        audit_lines = ["import " + module for module in all_modules] + [""]
        expected_lines = {}
        for name in audit_names:
            audit_lines.append("#print axioms _root_." + name)
            expected_lines[name] = len(audit_lines)
        audit_path = build / "E128AxiomAudit46fb.lean"
        audit_path.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        _, stdout, stderr = invoke("named-axioms",
            [compiler, "--json", "-j1", "-DElab.async=false", "-DwarningAsError=true", audit_path.name],
            build, env=env, timeout=request["compile_timeout_seconds"])
        if stderr.strip():
            raise ValueError("Unexpected named-audit stderr; preserve and inspect the raw stream")
        reports = axiom_reports(stdout, audit_path.name, expected_lines, pins["allowed_axioms"])
        for dest, expected in source_paths:
            require_binding(dest, expected)
        require_binding(contract_path, contract)
        for entry in result["objects"]:
            require_binding(build / (entry["module"].replace(".", "/") + ".olean"), entry)
        after = runtime_snapshot("after")
        if before != after:
            raise ValueError("Runtime identities changed during the replay")
        write_json(rec.root / "runtime-after.json", after)
        require([s["module"] for s in result["stages"] if s["kind"] == "strict_compile"] ==
                plan["assembly"]["new_modules"] + [contract["module"]], "Final new-module gate coverage differs")
        result.update(status="passed", original_d2_donor_verified=True, full_D2_donor_proved=True,
                      named_axioms=reports, audit_source=binding(audit_path),
                      exact_d2_endpoint=request["spec"]["mode"] == "full_d2_endpoint",
                      two_original_rows=request["spec"]["mode"] == "full_d2_endpoint" and bool(request["spec"].get("transfer_theorem")),
                      interpretation="All1272 source-bound leaf objects and the new semantic groups/root/literal guard passed. "
                      "The exact original D2 donor and rows1/4 endpoint contract passed. "
                      "No registered H2, full Erdos128, stock checker, or upstream acceptance is asserted.")
    except Exception as error:
        result.update(status="failed", error=f"{type(error).__name__}: {error}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed":
        print(result["error"], file=sys.stderr)
        return 1
    print("E128_D2_FULL_ORIGINAL_DONOR_VERIFIED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())


