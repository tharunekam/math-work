#!/usr/bin/env python3
"""Compile the provider at the pinned PNT checkout. Invoke with 'lake env python3' there."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
INPUTS = json.loads((HERE / "sources.json").read_text())
PROVIDERS = INPUTS["providers"]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def run(argv, **kwargs):
    return subprocess.check_output([str(arg) for arg in argv], text=True, **kwargs).strip()


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def check_equal(actual, expected, context):
    if actual != expected:
        raise ValueError(f"{context}: {actual!r} differs from {expected!r}")


def checkout(path, revision, check_mathlib=True):
    check_equal(run(["git", "-C", path, "rev-parse", "HEAD"]), revision, path)
    if check_mathlib:
        check_equal((path / "lean-toolchain").read_text().strip(), INPUTS["lean"], path)
        check_equal(run(["git", "-C", path / ".lake/packages/mathlib", "rev-parse", "HEAD"]),
                    INPUTS["mathlib"], path / ".lake/packages/mathlib")


def check_axioms(output, name):
    pattern = (r"^'" + re.escape(name) +
               r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
    found = re.findall(pattern, output, re.MULTILINE)
    if len(found) != 1:
        raise ValueError(f"Expected one axiom report for {name}; found {len(found)}")
    axioms = {x.strip() for x in found[0].split(",") if x.strip()}
    if axioms - ALLOWED:
        raise ValueError(f"{name} uses {sorted(axioms - ALLOWED)}")
    return sorted(axioms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pnt", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--full", action="store_true")
    for name in ("rh", "fc", "oma"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    if args.full and any(path is None for path in (args.rh, args.fc, args.oma)):
        parser.error("--full requires --rh, --fc, and --oma checkouts")
    pnt = args.pnt.resolve()
    checkout(pnt, PROVIDERS["pnt"]["rev"])
    for name, expected in PROVIDERS["pnt"]["closure"].items():
        path = pnt / (name.replace(".", "/") + ".lean")
        check_equal(git_blob(path), expected, path)

    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    objects = out / "objects"
    objects.mkdir()  # Refuse stale oleans from a previous attempt.
    paths = [objects]
    if args.full:
        rh, fc, oma = (p.resolve() for p in (args.rh, args.fc, args.oma))
        checkout(rh, PROVIDERS["rh"]["rev"])
        checkout(fc, PROVIDERS["canonical"]["formalConjectures"])
        checkout(oma, PROVIDERS["canonical"]["rev"], check_mathlib=False)
        check_equal(git_blob(rh / "src/Main.lean"), PROVIDERS["rh"]["mainBlob"], "Main.lean")
        check_equal(git_blob(fc / "FormalConjectures/ErdosProblems/687.lean"),
                    PROVIDERS["canonical"]["formalConjectures687"], "687.lean")
        for project, obj in ((rh, "Main"), (fc, "FormalConjectures/ErdosProblems/687")):
            lib = project / ".lake/build/lib/lean"
            if not (lib / (obj + ".olean")).is_file():
                raise ValueError(f"Missing compiled dependency {project}/{obj}")
            paths.append(lib)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([*(str(p) for p in paths), env["LEAN_PATH"]])
    env["LEAN_ABORT_ON_PANIC"] = "1"
    version = run(["lean", "--version"], env=env)
    if "version 4.33.1," not in version or INPUTS["leanKernel"][:10] not in version:
        raise ValueError("Unexpected compiler: " + version)
    # Ensure the inherited Lake environment resolves the verified PNT checkout.
    pnt_lib = pnt / ".lake/build/lib/lean"
    layers = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    if pnt_lib not in layers or not (pnt_lib / "PrimeNumberTheoremAnd/StrongPNT.olean").is_file():
        raise ValueError("Run 'lake build PrimeNumberTheoremAnd.StrongPNT' and 'lake env python3' in the pinned PNT project")
    receipt = {"stage": "full" if args.full else "analytic", "lean": version,
               "portCommit": run(["git", "-C", HERE, "rev-parse", "HEAD"]),
               "inputs": {k: v["rev"] for k, v in PROVIDERS.items()
                          if args.full or k in ("pnt", "analytic")},
               "modules": [], "axioms": {}, "complete": False}

    def compile_module(module, source, root, name=None, strict=True):
        relative = Path(*module.split("."))
        obj = objects / relative.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-j1", "--tstack=400000", "-DmaxHeartbeats=4000000",
               "--root=" + str(root), "-o", str(obj)]
        if module.startswith("Applications."):
            cmd.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"])
        # Preserve the credited proof body; 4.33.1 promotes this style-only lint to an error.
        if module == "Applications.RHLogDeriv":
            cmd.append("-Dlinter.unnecessarySeqFocus=false")
        if strict:
            cmd.append("-DwarningAsError=true")
        cmd.append(str(source))
        result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (module + ".log")).write_bytes(result.stdout)
        output = result.stdout.decode()
        print("$ " + " ".join(cmd), flush=True)
        print(output, end="", flush=True)
        receipt["modules"].append({"module": module, "gitBlob": git_blob(source), "command": cmd,
                                   "stdoutSha256": hashlib.sha256(result.stdout).hexdigest(),
                                   "exit": result.returncode})
        if result.returncode or "sorryAx" in output or "uses 'sorry'" in output:
            raise ValueError(f"Lean failed or reported a proof placeholder in {module}")
        if name is not None:
            receipt["axioms"][name] = check_axioms(output, name)

    try:
        for name in PROVIDERS["analytic"]["sourceBlobs"]:
            compile_module("Applications." + name, HERE / "Applications" / (name + ".lean"), HERE)
        compile_module("AnalyticAudit", HERE / "AnalyticAudit.lean", HERE, "Fleet687.Provider.analytic_window")
        if args.full:
            # OMA compiles accepted reduction filenames under these generated module names.
            src_dir = out / "canonical-src"
            (src_dir / "OMAReductions").mkdir(parents=True)
            for key, blob in PROVIDERS["canonical"]["reductions"].items():
                source = oma / "reductions" / (key + ".lean")
                check_equal(git_blob(source), blob, source)
                module = "OMAReductions.R_" + key.replace(".", "_")
                module_path = src_dir / (module.replace(".", "/") + ".lean")
                shutil.copyfile(source, module_path)
                compile_module(module, module_path, src_dir, strict=False)
            arithmetic = HERE / "PrimeWindows.lean"
            check_equal(git_blob(arithmetic), PROVIDERS["arithmetic"]["blob"], arithmetic)
            compile_module("PrimeWindows", arithmetic, HERE)
            compile_module("CanonicalGap", HERE / "CanonicalGap.lean", HERE, "Fleet687.Provider.gap_21_40")
        receipt["complete"] = True
    finally:
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    main()
