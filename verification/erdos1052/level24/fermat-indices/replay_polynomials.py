"""Replay the finite cyclotomic identities and the symbolic successor obstructions.

Run this file from a checkout of the research branch with Lean 4.33.1 on PATH.
It prints a deterministic JSON receipt and leaves the checkout untouched.
"""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
STAGE2 = ROOT / "verification/erdos1052/level18-seed/stage2"
SOURCE = ROOT / "lemmas"
VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
BASE = [STAGE2 / (name + ".lean") for name in ("SeedResidues", "SeedExponent", "Power53Order")]
BASE += [SOURCE / (name + ".lean") for name in ("Level24SeedArithmetic", "LowestCoefficient")]
PROOFS = ("OutsideSuccessorProduct", "Common53Successor", "Power53DyadicPeriod", "Level24CyclotomicValues")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(directory, *arguments):
    return subprocess.run(
        ["lean", *arguments], cwd=directory, check=True, text=True,
        stdout=subprocess.PIPE, env={**os.environ, "LEAN_PATH": str(directory)},
    ).stdout


def audit_reports(audit, output):
    names = re.findall(r"^#print axioms ([\w.]+)$", audit.read_text(), re.M)
    lines = output.splitlines()
    if not names or len(lines) != len(names):
        raise ValueError(f"Incomplete axiom report for {audit.name}")
    for name, line in zip(names, lines):
        match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms: \[([^]]*)\]", line)
        if not match or set(match[1].split(", ")) - STANDARD_AXIOMS:
            raise ValueError(f"Unexpected axiom report: {line}")
    return lines


def main():
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        compiler = run(directory, "--version").strip()
        if compiler != VERSION:
            raise ValueError(f"Expected {VERSION}, got {compiler}")
        receipt = {"compiler": compiler, "dependencies": [], "modules": []}
        for source in [*BASE, *(SOURCE / (name + ".lean") for name in PROOFS)]:
            name = source.stem
            shutil.copyfile(source, directory / source.name)
            build = ["-j1", "-DwarningAsError=true", "-o", name + ".olean", source.name]
            run(directory, *build)
            entry = {"source": str(source.relative_to(ROOT)), "sha256": digest(source),
                     "build": ["lean", *build], "build_exit": 0}
            if source in BASE:
                receipt["dependencies"].append(entry)
                continue
            audit = HERE / ("Check" + name + ".lean")
            shutil.copyfile(audit, directory / audit.name)
            check = ["-j1", "-DwarningAsError=true", audit.name]
            output = run(directory, *check)
            entry.update({"audit": str(audit.relative_to(ROOT)), "audit_sha256": digest(audit),
                          "check": ["lean", *check], "check_exit": 0,
                          "axiom_reports": audit_reports(audit, output)})
            receipt["modules"].append(entry)
        check_text = (HERE / "CheckLevel24CyclotomicValues.lean").read_text()
        rows = re.findall(r"successor_dvd \(by decide : \((\d+), (\d+)\) ∈ witnesses\)", check_text)
        certificate = json.loads((HERE / "cyclotomic.json").read_text())
        expected = [(r["d"], r["path"][0]) for r in certificate["splits"]]
        shared = certificate["shared_successor"]
        expected += [(d, shared["witness"]) for d in shared["indices"]]
        checked = [(int(d), int(q)) for d, q in rows]
        if checked != expected:
            raise ValueError("Concrete Lean examples do not match the arithmetic certificate")
        receipt["level24_successor_witnesses"] = checked
        print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
