#!/usr/bin/env python3
"""Replay the frozen conditional GPath support adapter; this is not the registered stock checker."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import Recorder, binding, relative, require_binding, utc, write_json

HERE = Path(__file__).resolve().parent
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    parser.add_argument("--request", required=True)
    parser.add_argument("--runtime", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    request_path = Path(args.request).resolve()
    runtime_path = Path(args.runtime).resolve()
    request = json.loads(request_path.read_bytes())
    runtime = json.loads(runtime_path.read_bytes())
    pins = json.loads((HERE / "pins.json").read_bytes())
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    result = {
        "schema_version": 1, "scope": "E128 GPath11 conditional original support and rounding adapter only",
        "registered_stock_verdict": None, "status": "running", "started_at_utc": utc(),
        "request": binding(request_path), "runtime": binding(runtime_path),
        "github_run": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_sha": os.environ.get("GITHUB_SHA"), "stages": [], "sources": [], "objects": [],
    }
    (rec.root / "request.json").write_bytes(request_path.read_bytes())
    (rec.root / "runtime.json").write_bytes(runtime_path.read_bytes())
    try:
        if request.get("schema_version") != 1 or request.get("kind") != "E128_GPATH_SUPPORT":
            raise ValueError("Wrong request schema or scope")
        if request["pins"] != binding(HERE / "pins.json") or runtime["pins"] != request["pins"]:
            raise ValueError("Environment pin binding mismatch")
        if runtime.get("status") != "prepared" or runtime["package_revisions"] != pins["packages"]:
            raise ValueError("Runtime was not prepared at all pinned package revisions")
        if not re.fullmatch(r"[a-f0-9]{40}", request["source_commit"]):
            raise ValueError("Invalid immutable source commit")
        if not request["modules"] or not request["theorems"]:
            raise ValueError("Empty proof or named axiom coverage")
        env = dict(os.environ)
        env.update(runtime["vars"])
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        compiler, checker = Path(runtime["compiler"]), Path(runtime["checker"])
        for binary in (compiler, checker):
            require_binding(binary, runtime["binaries"][binary.name])
        _, version, _ = rec.run("compiler-version", [compiler, "--version"], cwd=build, env=env)
        if pins["compiler_commit"] not in version.decode() or "4.33.1" not in version.decode():
            raise ValueError("Compiler identity changed")
        _, host, _ = rec.run("host-commit", ["git", "rev-parse", "HEAD"], cwd=repo)
        result["host_commit"] = host.decode().strip()
        _, source, _ = rec.run("source-commit", ["git", "rev-parse",
                              request["source_commit"] + "^{commit}"], cwd=repo)
        if source.decode().strip() != request["source_commit"]:
            raise ValueError("Source commit resolution changed")
        result["source_commit"] = request["source_commit"]
        result["support_scope"] = request["support_scope"]
        for name in request["theorems"]:
            if not NAME.fullmatch(name):
                raise ValueError("Invalid theorem name")
        names = [m["module"] for m in request["modules"]]
        if len(names) != len(set(names)):
            raise ValueError("Duplicate module name")
        # Every proof and adapter input is read from one immutable source tree.
        # Current working-tree bytes may already contain a later adapter milestone.
        for index, entry in enumerate(request["modules"] + request.get("data", [])):
            path = entry["path"]
            if Path(path).is_absolute() or ".." in Path(path).parts or ":" in path:
                raise ValueError("Invalid repository source path")
            if not (path.startswith(("lemmas/E128Session82f0/GPathSupport/",
                                     "verification/erdos128/session-82f0/gpath-support/"))
                    or path in (
                        "verification/erdos128/session-82f0/inputs/inputs/Interpolation.lean",
                        "verification/erdos128/session-82f0/inputs/inputs/W160Mask.lean",
                        "verification/erdos128/session-82f0/inputs/inputs/SupportLift.lean")):
                raise ValueError("Source is outside the owned GPathSupport packet and three exact original inputs")
            _, data, _ = rec.run(f"source-{index:03d}", ["git", "show",
                               request["source_commit"] + ":" + path], cwd=repo, timeout=60)
            if "module" in entry:
                module = entry["module"]
                if not NAME.fullmatch(module):
                    raise ValueError("Invalid module name")
                dest = build / (module.replace(".", "/") + ".lean")
            else:
                dest = rec.root / "inputs" / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            require_binding(dest, entry)
            result["sources"].append({"path": path, "snapshot": str(dest.relative_to(rec.root)),
                                      **binding(dest)})
        contract = request["contract"]
        if contract["module"] in names or not NAME.fullmatch(contract["module"]):
            raise ValueError("Invalid independent contract module")
        contract_path = build / (contract["module"].replace(".", "/") + ".lean")
        contract_path.parent.mkdir(parents=True, exist_ok=True)
        contract_path.write_bytes(contract["content"].encode())
        require_binding(contract_path, contract)
        result["contract"] = {"module": contract["module"], **binding(contract_path)}
        all_modules = names + [contract["module"]]
        compile_timeout = request.get("compile_timeout_seconds", 1800)
        kernel_timeout = request.get("kernel_timeout_seconds", 1800)
        if not 1 <= compile_timeout <= 3600 or not 1 <= kernel_timeout <= 3600:
            raise ValueError("Out-of-range bounded verification timeout")
        for module in all_modules:
            stem = module.replace(".", "/")
            src = build / (stem + ".lean")
            obj = build / (stem + ".olean")
            record, stdout, stderr = rec.run("compile-" + module,
                [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                 "-o", obj.relative_to(build), src.relative_to(build)],
                cwd=build, env=env, timeout=compile_timeout)
            # The compiler enforces warnings; retain an additional explicit diagnostic gate.
            if re.search(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.", stdout + stderr):
                raise ValueError("Forbidden diagnostic in " + module)
            if not obj.is_file() or not obj.stat().st_size:
                raise ValueError("Compiler did not produce an object for " + module)
            result["objects"].append({"module": module, **binding(obj)})
            result["stages"].append({"kind": "strict_compile", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            rec.run("kernel-" + module, [checker, "--verbose", module],
                    cwd=build, env=env, timeout=kernel_timeout)
            result["stages"].append({"kind": "fresh_kernel", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            write_json(rec.root / "progress.json", result)
        # A separate process freshly imports all checked objects and reports each named theorem.
        audit_path = build / "E128AxiomAudit82f0.lean"
        if "E128AxiomAudit82f0" in all_modules:
            raise ValueError("Reserved audit module collision")
        audit_names = request["theorems"] + ["E128Expected82f0.exact_type"]
        audit = "".join("import " + name + "\n" for name in all_modules)
        audit += "\n".join("#print axioms " + name for name in audit_names) + "\n"
        audit_path.write_bytes(audit.encode())
        _, stdout, stderr = rec.run("named-axioms",
            [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", audit_path.name],
            cwd=build, env=env, timeout=compile_timeout)
        output = stdout.decode("utf-8", errors="strict")
        if re.search(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.", stdout + stderr):
            raise ValueError("Forbidden fresh-import diagnostic")
        axioms = {}
        for name in audit_names:
            pattern = r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]"
            found = re.search(pattern, output)
            if found:
                actual = {x.strip() for x in found.group(1).split(",") if x.strip()}
            elif re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", output):
                actual = set()
            else:
                raise ValueError("Missing named axiom report: " + name)
            if not actual <= set(pins["allowed_axioms"]):
                raise ValueError("Unapproved named axiom dependency: " + name)
            axioms[name] = sorted(actual)
        result.update(status="passed", named_axioms=axioms, audit_source=binding(audit_path),
                      interpretation="Exact conditional GPath support adapter passed strict compilation, "
                      "independent type import and fresh kernel replay. No full E128 or stock result.")
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed":
        print(result["error"], file=sys.stderr)
        return 1
    print("E128_GPATH_SUPPORT_VERIFICATION_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
