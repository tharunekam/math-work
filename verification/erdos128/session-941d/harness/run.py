#!/usr/bin/env python3
"""Authenticated historical object replay and strict GPath donor composition.

Normal leanchecker replay checks every named custom module explicitly against
ordinary pinned imports. This driver does not describe that as --fresh replay.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import Recorder, binding, require_binding, utc, write_json
from reuse import stage

HERE = Path(__file__).resolve().parent
SESSION = "sess-20261214-0559-941d"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repository", required=True)
    ap.add_argument("--request", required=True)
    ap.add_argument("--runtime", required=True)
    ap.add_argument("--mode", choices=("shard", "final"), required=True)
    ap.add_argument("--index", type=int)
    ap.add_argument("--work", required=True)
    ap.add_argument("--output", required=True)
    args = ap.parse_args()
    repo = Path(args.repository).resolve()
    request_path = Path(args.request).resolve()
    runtime_path = Path(args.runtime).resolve()
    req = json.loads(request_path.read_bytes())
    runtime = json.loads(runtime_path.read_bytes())
    pins = json.loads((HERE / "pins.json").read_bytes())
    rec = Recorder(args.output)
    work = Path(args.work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    result = {
        "schema_version": 1, "session_id": SESSION, "status": "running",
        "started_at_utc": utc(), "mode": args.mode, "index": args.index,
        "source_commit": req["source_commit"],
        "workflow_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request": binding(request_path), "runtime": binding(runtime_path),
        "verification_kind": "explicit_module_kernel_replay",
        "mathlib_import_trust": "ordinary pinned imported environment; not --fresh",
        "scope": "Original real GPath donor and fourteen-container adapter only; not registered Erdős 128 closure",
        "kernel_modules": [], "compiled_modules": [],
    }
    try:
        if any(work.iterdir()):
            raise ValueError("Work directory must initially be empty")
        if req["session_id"] != SESSION:
            raise ValueError("Wrong ownership session")
        if not re.fullmatch(r"[0-9a-f]{40}", req["source_commit"]):
            raise ValueError("Request must bind an exact source commit")
        if runtime["status"] != "prepared" or runtime["package_revisions"] != pins["packages"]:
            raise ValueError("Runtime is not the exact pinned package environment")
        require_binding(HERE / "pins.json", runtime["pins"])
        for label in ("compiler", "checker", "lake"):
            binary = Path(runtime[label])
            require_binding(binary, runtime["binaries"][binary.name])
        require_binding(Path(runtime["formal_directory"]) /
                        ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean",
                        runtime["mathlib_root_object"])
        if args.mode == "shard" and args.index not in range(12):
            raise ValueError("Shard index must be in [0, 11]")
        if args.mode == "final" and args.index is not None:
            raise ValueError("Final mode cannot take a shard index")
        specs = req["artifacts"]
        if specs != json.loads((HERE / "artifacts.json").read_bytes()):
            raise ValueError("Artifact specifications differ from the pinned manifest")
        all_shards = specs["shards"]
        if sorted(s["index"] for s in all_shards) != list(range(12)):
            raise ValueError("Request must bind all twelve real shards exactly once")
        selected = all_shards if args.mode == "final" else [
            s for s in all_shards if s["index"] == args.index]
        staged = stage(specs["source"], selected, work / "reuse", rec.root / "reuse")
        plan = staged["plan"]
        sources = Path(staged["source_dir"]).resolve()
        objects = Path(staged["object_dir"]).resolve()
        result["authenticated_reuse"] = staged["manifest"]
        compiler, checker = Path(runtime["compiler"]), Path(runtime["checker"])
        env = dict(os.environ)
        env.update(runtime["vars"])
        env.pop("GH_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        # The private staged directory is searched first. No alternate custom
        # objects are admitted; the helper authenticates every old sidecar.
        env["LEAN_PATH"] = str(objects) + os.pathsep + runtime["vars"]["LEAN_PATH"]
        result["effective_lean_path"] = env["LEAN_PATH"]
        _, version, err = rec.run("compiler-version", [compiler, "--version"],
                                  cwd=objects, env=env)
        if err or pins["compiler_commit"] not in version.decode() or "4.33.1" not in version.decode():
            raise ValueError("Compiler version does not match the pinned release")
        result["compiler_version"] = version.decode().strip()
        limits = req["timeouts"]
        for key in ("compile_seconds", "kernel_seconds"):
            if not 1 <= int(limits[key]) <= 7200:
                raise ValueError("Invalid bounded timeout")
        evidence_sources = rec.root / "compiled-sources"
        evidence_sources.mkdir()
        obj_bindings = {}

        def module_path(module):
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*", module):
                raise ValueError("Invalid Lean module name")
            return Path(*module.split("."))

        def check(module):
            rel = module_path(module)
            chosen = objects / rel.with_suffix(".olean")
            if not chosen.is_file():
                raise ValueError("Missing staged object for " + module)
            # Bind the primary file and every optional sidecar selected by Lean.
            current = {}
            for suffix in (".olean", ".olean.server", ".olean.private", ".ir"):
                p = objects / (str(rel) + suffix)
                if p.is_file():
                    current[suffix] = binding(p)
            if ".olean.private" in current and ".olean.server" not in current:
                raise ValueError("Private sidecar without server sidecar")
            command = [str(checker), "--verbose", module]
            _, out, err = rec.run("kernel-" + module, command, cwd=objects, env=env,
                                  timeout=int(limits["kernel_seconds"]))
            marker = ("replaying " + module).encode()
            if out.splitlines() != [marker] or err:
                raise ValueError("Unexpected kernel replay output for " + module)
            for suffix, expected in current.items():
                require_binding(objects / (str(rel) + suffix), expected)
            obj_bindings[module] = current
            result["kernel_modules"].append(module)
            write_json(rec.root / "progress.json", result)

        def compile_module(module, data):
            rel = module_path(module)
            src = objects / rel.with_suffix(".lean")
            dst = objects / rel.with_suffix(".olean")
            src.parent.mkdir(parents=True, exist_ok=True)
            # Every compilation is from a source with no preexisting object family.
            if any((objects / (str(rel) + s)).exists()
                   for s in (".olean", ".olean.server", ".olean.private", ".ir")):
                raise ValueError("Refuse to compile over an existing module " + module)
            src.write_bytes(data)
            saved = evidence_sources / rel.with_suffix(".lean")
            saved.parent.mkdir(parents=True, exist_ok=True)
            saved.write_bytes(data)
            command = [compiler, "--trust=0", "-j1", "-DElab.async=false",
                       "-DwarningAsError=true", "-s", "131072",
                       "-o", rel.with_suffix(".olean"), rel.with_suffix(".lean")]
            _, out, err = rec.run("compile-" + module, command, cwd=objects, env=env,
                                  timeout=int(limits["compile_seconds"]))
            if out or err or not dst.is_file() or not dst.stat().st_size:
                raise ValueError("Strict compilation must produce an object with empty streams: " + module)
            result["compiled_modules"].append({"module": module, "source": binding(src)})
            check(module)

        if args.mode == "shard":
            expected = ["GPRealBase"] + ["GPReal" + n for n in plan["shards"][args.index]]
            for module in expected:
                check(module)
            if result["kernel_modules"] != expected:
                raise ValueError("Incomplete shard kernel coverage")
            result["status"] = "kernel_shard_pass"
        else:
            for node in plan["final"]:
                module = "GPReal" + node
                data = (sources / (module + ".lean")).read_bytes()
                if sha(data) != plan["sources"][module]:
                    raise ValueError("Final join source mismatch")
                compile_module(module, data)
            for spec in req["new_modules"]:
                path = spec["path"]
                if Path(path).is_absolute() or ".." in Path(path).parts:
                    raise ValueError("New source path is not repository-relative")
                data = subprocess.check_output(
                    ["git", "show", req["source_commit"] + ":" + path], cwd=repo)
                if len(data) != spec["bytes"] or sha(data) != spec["sha256"]:
                    raise ValueError("Pinned new source mismatch: " + path)
                compile_module(spec["module"], data)
            theorem_names = req["theorems"]
            if len(set(theorem_names)) != len(theorem_names):
                raise ValueError("Duplicate audited theorem")
            for name in theorem_names:
                module_path(name)
            audit = "import E128Session941d.GPathAdapter\n\n"
            for name in theorem_names:
                audit += "#check " + name + "\n#print axioms " + name + "\n"
            (objects / "FreshImportAudit.lean").write_text(audit)
            (rec.root / "FreshImportAudit.lean").write_text(audit)
            _, out, err = rec.run(
                "fresh-import-and-axioms",
                [compiler, "--trust=0", "-j1", "-DElab.async=false",
                 "-DwarningAsError=true", "-s", "131072", "FreshImportAudit.lean"],
                cwd=objects, env=env, timeout=int(limits["compile_seconds"]))
            if err or re.search(rb"\b(?:error|warning):|sorryAx", out):
                raise ValueError("Fresh import diagnostics")
            matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",
                                 out.decode())
            axioms = {}
            for name, raw in matches:
                if name in axioms:
                    raise ValueError("Duplicate named axiom output")
                values = [v.strip() for v in raw.split(",") if v.strip()]
                if not set(values).issubset(set(pins["allowed_axioms"])):
                    raise ValueError("Unapproved axioms in " + name)
                axioms[name] = values
            for name in re.findall(r"\'([^\']+)\' does not depend on any axioms", out.decode()):
                if name in axioms:
                    raise ValueError("Duplicate named axiom output")
                axioms[name] = []
            if set(axioms) != set(theorem_names):
                raise ValueError("Missing or unexpected named axiom report")
            result["theorem_axioms"] = axioms
            result["status"] = "donor_and_support_composition_pass"
        write_json(rec.root / "object-bindings.json", obj_bindings)
    except Exception as exc:
        result.update(status="verification_failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "result.json", result)
        rec.index()
    if result["status"] not in ("kernel_shard_pass", "donor_and_support_composition_pass"):
        print(result.get("error", "unknown failure"), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
