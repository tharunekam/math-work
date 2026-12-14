#!/usr/bin/env python3
"""Strict local compilation, literal type, fresh kernels, and axiom audit for D0 helpers."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from common import Recorder, binding, require_binding, utc, write_json

MODULES = ["CompactSelection", "Compact.Algebra", "Compact.Capacity", "Compact.Half",
           "Compact.Certificate", "Compact.Tree"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINNED_COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--repository", required=True)
    p.add_argument("--environment", required=True)
    p.add_argument("--output", required=True)
    args = p.parse_args()
    repo = Path(args.repository).resolve()
    runtime = json.loads(Path(args.environment).read_bytes())
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    env = dict(os.environ)
    env.update({k: runtime[k] for k in ["PATH", "LEAN_PATH", "MATHLIB_CACHE_DIR"]})
    env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
    compiler = Path(runtime["compiler"])
    checker = Path(runtime["kernel_checker"])
    formal = Path(runtime["formal_directory"])
    result = {"session_id": "sess-20261214-0603-1a4f", "status": "running",
              "scope": "Generic 14-coordinate certificate semantics only; no concrete donor certificate",
              "registered_stock_verdict": None, "started_at_utc": utc(),
              "sources": [], "objects": [], "stages": [],
              "compiler": binding(compiler), "kernel_checker": binding(checker)}
    try:
        _, version, _ = rec.run("compiler-version", [compiler, "--version"], cwd=build, env=env)
        assert PINNED_COMPILER in version.decode() and "4.33.1" in version.decode()
        result["compiler_version"] = version.decode().strip()
        _, base, _ = rec.run("base-commit", ["git", "rev-parse", "HEAD"], cwd=repo)
        result["base_commit"] = base.decode().strip()
        for name, directory, expected in [("formal", formal, FORMAL),
                                         ("mathlib", formal / ".lake/packages/mathlib", MATHLIB)]:
            _, head, _ = rec.run(name + "-revision", ["git", "rev-parse", "HEAD"], cwd=directory)
            assert head.decode().strip() == expected
            result[name + "_commit"] = expected
        manifest = json.loads((formal / "lake-manifest.json").read_bytes())
        pins = json.loads((HERE.parents[2] / "harness/pins.json").read_bytes()) if (
            HERE.parents[2] / "harness/pins.json").exists() else None
        packages = {x["name"]: x["rev"] for x in manifest["packages"]}
        for name, expected in packages.items():
            _, head, _ = rec.run("package-" + name, ["git", "rev-parse", "HEAD"],
                                cwd=formal / ".lake/packages" / name)
            assert head.decode().strip() == expected
        result["package_revisions"] = packages
        (rec.root / "lake-manifest.json").write_bytes((formal / "lake-manifest.json").read_bytes())
        full_names = []
        for short in MODULES:
            module = "E128Session1a4f." + short
            path = Path("lemmas") / (module.replace(".", "/") + ".lean")
            data = (repo / path).read_bytes()
            assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", data)
            dest = build / (module.replace(".", "/") + ".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            result["sources"].append({"path": str(path), **binding(dest)})
            full_names.append(module)
        expected = build / "E128Expected1a4f.lean"
        expected.write_bytes((HERE / "expected.lean").read_bytes())
        result["contract"] = binding(expected)
        full_names.append("E128Expected1a4f")
        for module in full_names:
            rel = Path(module.replace(".", "/"))
            src, obj = rel.with_suffix(".lean"), rel.with_suffix(".olean")
            _, stdout, stderr = rec.run("compile-" + module,
                [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", obj, src],
                cwd=build, env=env, timeout=1800)
            assert not re.search(rb"\b(?:error|warning):|sorryAx", stdout + stderr)
            result["stages"].append({"module": module, "kind": "strict_compile", "exit": 0})
            result["objects"].append({"module": module, **binding(build / obj)})
            rec.run("kernel-" + module, [checker, "--verbose", module], cwd=build, env=env, timeout=1800)
            result["stages"].append({"module": module, "kind": "fresh_kernel", "exit": 0})
            write_json(rec.root / "progress.json", result)
        names = ["E128Session1a4f.CompactSelection.exists_le_of_positive_weighted_sum",
                 "E128Session1a4f.Compact.dual_sound", "E128Session1a4f.Compact.takeHalf_capacity",
                 "E128Session1a4f.Compact.leaf_sound", "E128Session1a4f.Compact.tree_sound",
                 "E128Expected1a4f.exact_type"]
        audit = build / "E128AxiomAudit1a4f.lean"
        audit.write_text("import E128Expected1a4f\n" +
                         "\n".join("#print axioms " + n for n in names) + "\n")
        _, stdout, stderr = rec.run("named-axioms", [compiler, "-j1", "-DElab.async=false",
            "-DwarningAsError=true", audit.name], cwd=build, env=env, timeout=1800)
        assert not re.search(rb"\b(?:error|warning):|sorryAx", stdout + stderr)
        named = {}
        for name in names:
            match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", stdout.decode())
            if match:
                actual = {x.strip() for x in match.group(1).split(",") if x.strip()}
            else:
                assert "'" + name + "' does not depend on any axioms" in stdout.decode()
                actual = set()
            assert actual <= AXIOMS
            named[name] = sorted(actual)
        for item in result["sources"]:
            require_binding(repo / item["path"], item)
        result.update(status="passed", named_axioms=named, build_directory=str(build),
                      audit_source=binding(audit))
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
