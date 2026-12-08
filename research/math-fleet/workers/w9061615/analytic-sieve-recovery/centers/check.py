#!/usr/bin/env python3
"""Check the pinned canonical ancestors and the translated-strip theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

OMA = "29bbc75a258897458ffe4845d25150294293815c"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ROOT = "Erdos687.erdos_687.parts.iii.R3"
NAMESPACE = "Fleet687.TranslatedPrimeStrip"
TARGETS = [f"{NAMESPACE}.{name}" for name in ("right_strip_exact", "right_strip", "left_strip_exact")]


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def main():
    canonical, formal, output = (Path(p).resolve() for p in sys.argv[1:])
    source = Path(__file__).resolve().parent
    for directory, pin in [(canonical, OMA), (formal, FC)]:
        if git(directory, "rev-parse", "HEAD") != pin:
            raise ValueError(f"checkout pin mismatch: {directory}")
    output.mkdir(parents=True, exist_ok=False)
    objects = output / "objects"
    (objects / "OMAReductions").mkdir(parents=True)
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=formal, text=True).strip()
    if not re.search(r"version 4\.33\.1\b", version):
        raise ValueError("unexpected Lean version: " + version)
    hash_source = git(source, "rev-parse", "HEAD")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(objects), env.get("LEAN_PATH")]))
    receipt = {"worker_commit": hash_source, "canonical_commit": OMA, "formal_conjectures_commit": FC,
               "lean_version": version, "targets": TARGETS, "modules": []}
    deps = [
        (canonical / "reductions" / (ROOT + ".lean"), "f4a910c71de93d91c9e57afcedd98fec9236aa67",
         objects / "OMAReductions" / ("R_" + ROOT.replace(".", "_") + ".lean")),
        (canonical / "proofs" / (ROOT + ".H1.lean"), "5d745d837c0d809e1826950a2e82c662915d2936",
         objects / "AcceptedGap.lean"),
        (source / "TranslatedPrimeStrip.lean", None, objects / "TranslatedPrimeStrip.lean"),
    ]
    for original, blob, staged in deps:
        actual_blob = git(original.parent, "hash-object", str(original))
        if blob and actual_blob != blob:
            raise ValueError(f"blob mismatch: {original}")
        shutil.copyfile(original, staged)
        cmd = ["lake", "env", "lean", "-j1", "--root=" + str(objects)]
        if blob is None:
            if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by)\b", staged.read_bytes()):
                raise ValueError("unexpected proof directive")
            cmd.append("-DwarningAsError=true")
        cmd.extend(["-o", str(staged.with_suffix(".olean")), str(staged)])
        log_path = output / (staged.stem + ".log")
        with log_path.open("wb") as log:
            run = subprocess.run(cmd, cwd=formal, env=env, stdout=log, stderr=subprocess.STDOUT)
        data = log_path.read_bytes()
        stdout = data.decode()
        receipt["modules"].append({"module": staged.stem, "source_blob": actual_blob,
                                   "command": cmd, "log": log_path.name, "exit": run.returncode,
                                   "log_sha256": hashlib.sha256(data).hexdigest()})
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        if run.returncode or "sorryAx" in stdout or "uses 'sorry'" in stdout:
            raise SystemExit(run.returncode or 1)
    receipt["axioms"] = {}
    for target in TARGETS:
        report = re.findall("'" + re.escape(target) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", stdout)
        if len(report) != 1:
            raise ValueError(f"missing or repeated axiom report: {target}")
        axioms = sorted(a.strip() for a in report[0].split(",") if a.strip())
        if set(axioms) - {"Classical.choice", "propext", "Quot.sound"}:
            raise ValueError(f"unexpected axioms: {axioms}")
        receipt["axioms"][target] = axioms
    receipt["verified"] = True
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
