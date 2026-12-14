#!/usr/bin/env python3
"""Compile a source-bound numerical module DAG and independently replay each kernel.

Session sess-20261214-0603-1a4f. A passed numerical manifest is not a claim that
the original donor bridge, registered E128 theorem, or upstream check passed.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "generic"))
from common import Recorder, binding, require_binding, relative, utc, write_json

SESSION = "sess-20261214-0603-1a4f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BAD_OUTPUT = re.compile(rb"\b(?:error|warning):|sorryAx")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--environment", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--generic-receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=1800)
    args = parser.parse_args()
    assert 1 <= args.jobs <= 8
    repo = args.repository.resolve()
    runtime = json.loads(args.environment.read_bytes())
    manifest = json.loads(args.manifest.read_bytes())
    generic = json.loads(args.generic_receipt.read_bytes())
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    result = dict(session_id=SESSION, status="running", started_at_utc=utc(),
                  scope=manifest.get("scope", "Numerical certificate modules only"),
                  original_donor_verdict=None, registered_stock_verdict=None,
                  manifest=binding(args.manifest), modules={}, sources=[])
    (rec.root / "manifest.json").write_bytes(args.manifest.read_bytes())
    (rec.root / "executed-run.py").write_bytes(Path(__file__).read_bytes())
    env = dict(os.environ)
    env.update({k: runtime[k] for k in ["PATH", "LEAN_PATH", "MATHLIB_CACHE_DIR"]})
    generic_build = Path(generic["build_directory"])
    env["LEAN_PATH"] = os.pathsep.join([str(build), str(generic_build), env["LEAN_PATH"]])
    compiler, checker = Path(runtime["compiler"]), Path(runtime["kernel_checker"])
    modules = {}
    try:
        assert generic["status"] == "passed"
        require_binding(compiler, generic["compiler"])
        require_binding(checker, generic["kernel_checker"])
        # Lean resolves an existing root namespace in the first import directory.
        # Put the authenticated common objects in this same namespace tree.
        index = {}
        for line in (args.generic_receipt.parent / "SHA256SUMS").read_text().splitlines():
            digest, relpath = line.split("  ", 1)
            index[relpath] = digest
        result["generic_imports"] = []
        for item in generic["objects"]:
            rel = Path(item["module"].replace(".", "/"))
            primary = generic_build / rel.with_suffix(".olean")
            require_binding(primary, item)
            for suffix in (".olean", ".olean.private", ".olean.server", ".ir"):
                source = generic_build / rel.with_suffix(suffix)
                if not source.exists():
                    continue
                info = binding(source)
                indexed = str(source.relative_to(args.generic_receipt.parent.resolve()))
                assert index[indexed] == info["sha256"]
                target = build / rel.with_suffix(suffix)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
                result["generic_imports"].append(dict(path=str(target.relative_to(build)), **info))
        for item in generic["sources"]:
            require_binding(relative(repo, item["path"]), item)
        result["generic_receipt"] = binding(args.generic_receipt)
        result["compiler"], result["kernel_checker"] = binding(compiler), binding(checker)
        _, stdout, _ = rec.run("compiler-version", [compiler, "--version"], cwd=build, env=env)
        assert COMPILER_COMMIT in stdout.decode() and "4.33.1" in stdout.decode()
        result["compiler_version"] = stdout.decode().strip()
        _, stdout, _ = rec.run("source-revision", ["git", "rev-parse", "HEAD"], cwd=repo)
        result["source_revision"] = stdout.decode().strip()
        for entry in manifest["modules"]:
            module = entry["module"]
            assert re.fullmatch(r"E128Session1a4f(?:\.[A-Za-z_][A-Za-z_0-9]*)+", module)
            assert module not in modules
            source = relative(repo, entry["source"])
            raw = source.read_bytes()
            assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
            assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", raw)
            rel = Path(module.replace(".", "/"))
            dest = build / rel.with_suffix(".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            imports = set(re.findall(r"^\s*import\s+(\S+)", raw.decode(), re.M))
            modules[module] = dict(entry=entry, rel=rel, imports=imports)
            result["sources"].append(dict(path=entry["source"], **binding(dest)))
        assert modules
        for value in modules.values():
            value["deps"] = value["imports"] & modules.keys()

        def compile_module(module):
            item = modules[module]
            worker = Recorder(rec.root / "modules" / module)
            verdict = dict(module=module, status="running", started_at_utc=utc())
            try:
                src, obj = item["rel"].with_suffix(".lean"), item["rel"].with_suffix(".olean")
                _, out, err = worker.run("strict-compile", [compiler, "-j1", "-DElab.async=false",
                    "-DwarningAsError=true", "-o", obj, src], cwd=build, env=env, timeout=args.timeout)
                assert not BAD_OUTPUT.search(out + err)
                verdict["source"] = binding(build / src)
                verdict["object"] = binding(build / obj)
                _, out, err = worker.run("fresh-kernel", [checker, "--verbose", module],
                    cwd=build, env=env, timeout=args.timeout)
                assert not BAD_OUTPUT.search(out + err)
                verdict["status"] = "passed"
            except Exception as exc:
                verdict.update(status="failed", error=f"{type(exc).__name__}: {exc}")
            finally:
                verdict["ended_at_utc"] = utc()
                write_json(worker.root / "verdict.json", verdict)
                worker.index()
            return verdict

        pending, passed, active = set(modules), set(), {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or active:
                ready = sorted(n for n in pending if modules[n]["deps"] <= passed)
                for name in ready[:args.jobs - len(active)]:
                    pending.remove(name)
                    active[pool.submit(compile_module, name)] = name
                if not active:
                    raise ValueError("Cyclic or unavailable module dependencies")
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                failed = False
                for future in done:
                    name = active.pop(future)
                    verdict = future.result()
                    result["modules"][name] = verdict
                    if verdict["status"] == "passed":
                        passed.add(name)
                    else:
                        failed = True
                write_json(rec.root / "progress.json", result)
                if failed:
                    # Finish already-running checks, but launch no downstream modules.
                    for future, name in active.items():
                        result["modules"][name] = future.result()
                    active.clear()
                    raise RuntimeError("A strict compilation or fresh kernel gate failed")
        audit_imports, names = manifest["audit_imports"], manifest["audit_names"]
        assert audit_imports and names and set(audit_imports) <= modules.keys()
        assert all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", n) for n in names)
        audit = build / "E128NumericAudit1a4f.lean"
        audit.write_text("\n".join("import " + n for n in audit_imports) + "\n" +
                         "\n".join("#print axioms " + n for n in names) + "\n")
        _, out, err = rec.run("named-axioms", [compiler, "-j1", "-DElab.async=false",
            "-DwarningAsError=true", audit.name], cwd=build, env=env, timeout=args.timeout)
        assert not BAD_OUTPUT.search(out + err)
        named = {}
        for name in names:
            match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", out.decode())
            if match:
                actual = {x.strip() for x in match.group(1).split(",") if x.strip()}
            else:
                assert "'" + name + "' does not depend on any axioms" in out.decode()
                actual = set()
            assert actual <= ALLOWED
            named[name] = sorted(actual)
        for source in result["sources"]:
            require_binding(relative(repo, source["path"]), source)
        result.update(status="passed", named_axioms=named, build_directory=str(build))
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
