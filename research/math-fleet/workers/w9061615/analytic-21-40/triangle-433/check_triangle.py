#!/usr/bin/env python3
"""Materialize Chen's 4.33.1 analytic inputs and check the independent 21/40 specialization."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
AUDIT = json.loads((HERE / "source-audit.json").read_text())
PINS = AUDIT["port"]
TRIANGLE_MODULES = ["TriangleIdentity", "TriangleMass", "WeightedHeadTail", "TriangleContour",
                    "TrianglePointwise", "TriangleResidues"]
REPORTS = {
    "TrianglePowerBudget": ["Fleet687.Triangle.budget"],
    "TrianglePowerWindow": ["Fleet687.Triangle.power_window", "Fleet687.Triangle.natural_gap"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def check_file(path, expected):
    data = path.read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if actual != expected:
        raise ValueError(f"{path}: expected {expected}, found {actual}")


def prepare(cube, cryptids, work):
    if git(cube, "rev-parse", "HEAD") != PINS["cube_provider_revision"]:
        raise ValueError("Unexpected Chen checkout")
    if git(cryptids, "rev-parse", "HEAD") != PINS["cryptids_revision"]:
        raise ValueError("Unexpected Cryptids checkout")
    work.mkdir(parents=True)  # Require a fresh workspace; stale objects can mask missing imports.
    src = cube / "research/cryptids"
    compat = src / "backport433"
    for rel, sha in PINS["source_blobs"].items():
        check_file(cube / rel, sha)
    for rel, sha in PINS["cryptids_source_blobs"].items():
        check_file(cryptids / rel, sha)
        (work / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(cryptids / rel, work / rel)
    shutil.copyfile(cryptids / "LICENSE", work / "CRYPTIDS-LICENSE")
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "MATHLIB-LICENSE"]:
        shutil.copyfile(compat / name, work / name)
    for name in ["HUBBARD-LICENSE", "HUBBARD-NOTICE"]:
        shutil.copyfile(src / name, work / name)
    shutil.copytree(compat / "Compat", work / "Compat")
    for name in TRIANGLE_MODULES + ["TriangleNumerics"]:
        shutil.copyfile(src / (name + ".lean"), work / (name + ".lean"))
    # The original compatibility patch also contains this hunk; the finite checker is not compiled.
    (work / "finite").mkdir()
    shutil.copyfile(src / "finite/PrattCore.lean", work / "finite/PrattCore.lean")
    for patch in ["cryptids-433.patch", "cube-433.patch"]:
        subprocess.run(["git", "apply", str(compat / patch)], cwd=work, check=True)
    for name in REPORTS:
        shutil.copyfile(HERE / (name + ".lean"), work / (name + ".lean"))
    roots = set()
    for path in work.rglob("*.lean"):
        if path.parent.name == "finite" or path.name == "TriangleNumerics.lean":
            continue
        roots.update(re.findall(r"^(?:public )?import (Mathlib(?:\.[\w]+)*)$", path.read_text(), re.MULTILINE))
    if not roots or "Mathlib" in roots:
        raise ValueError(f"Expected a selective analytic Mathlib closure, got {sorted(roots)}")
    (work / "mathlib-roots.txt").write_text("\n".join(sorted(roots)) + "\n")


def verify(work, out):
    out.mkdir(parents=True, exist_ok=True)
    receipts = {"stage": "conditional triangle specialization",
                "commit": git(HERE, "rev-parse", "HEAD"),
                "lean": subprocess.check_output(["lean", "--version"], cwd=work, text=True).strip(),
                "provider": PINS["cube_provider_revision"], "cryptids": PINS["cryptids_revision"],
                "mathlib": git(work / ".lake/packages/mathlib", "rev-parse", "HEAD"),
                "modules": [], "axioms": {}, "complete": False}
    if PINS["kernel"] not in receipts["lean"] or receipts["mathlib"] != PINS["mathlib"]:
        raise ValueError("The compiler or Mathlib is not at the recorded version")
    objects = work / ".lake/build/lib/lean"
    objects.mkdir(parents=True, exist_ok=True)

    def execute(name, argv):
        print("$ " + " ".join(map(str, argv)), flush=True)
        p = subprocess.run(argv, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (name + ".log")).write_bytes(p.stdout)
        output = p.stdout.decode()
        print(output, end="", flush=True)
        entry = {"name": name, "command": list(map(str, argv)), "exit": p.returncode,
                 "stdout_sha256": hashlib.sha256(p.stdout).hexdigest()}
        source = work / (name + ".lean")
        if source.is_file():
            entry["source_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
        receipts["modules"].append(entry)
        if p.returncode or re.search(r"uses 'sorry'|sorryAx", output):
            raise ValueError("Compiler failure or proof placeholder in " + name)
        return output

    def compile_module(name, owned=False):
        argv = ["lake", "env", "lean", "-j1"]
        if owned:
            argv.append("-DwarningAsError=true")
        output = execute(name, argv + ["-o", str(objects / (name + ".olean")), name + ".lean"])
        for decl in REPORTS.get(name, []):
            pat = (r"^'" + re.escape(decl) +
                   r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
            matches = re.findall(pat, output, re.MULTILINE)
            if len(matches) != 1:
                raise ValueError(f"Missing or nonunique axiom audit for {decl}")
            axioms = {a.strip() for a in matches[0].split(",") if a.strip()}
            if axioms - ALLOWED:
                raise ValueError(f"{decl} uses {sorted(axioms - ALLOWED)}")
            receipts["axioms"][decl] = sorted(axioms)

    try:
        compile_module("TrianglePowerBudget", owned=True)
        execute("Cryptids", ["lake", "build", "+Cryptids.Semantics.Riemann.WeightedStieltjes:olean",
                             "+Cryptids.Semantics.Riemann.DigammaBinet:olean",
                             "+Cryptids.Semantics.Riemann.HorizontalBounds:olean"])
        for name in TRIANGLE_MODULES:
            compile_module(name)
        compile_module("TrianglePowerWindow", owned=True)
        receipts["complete"] = True
    finally:
        (out / "receipt.json").write_text(json.dumps(receipts, indent=2) + "\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    prep = sub.add_parser("prepare")
    prep.add_argument("cube", type=Path)
    prep.add_argument("cryptids", type=Path)
    prep.add_argument("work", type=Path)
    ver = sub.add_parser("verify")
    ver.add_argument("work", type=Path)
    ver.add_argument("out", type=Path)
    args = p.parse_args()
    if args.action == "prepare":
        prepare(args.cube.resolve(), args.cryptids.resolve(), args.work.resolve())
    else:
        verify(args.work.resolve(), args.out.resolve())


if __name__ == "__main__":
    main()
