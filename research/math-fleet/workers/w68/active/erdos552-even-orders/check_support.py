"""Rebuild the exact W18 dependencies and audit every new public theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

workspace = Path(os.environ["GITHUB_WORKSPACE"])
formal = workspace / "formal"
packet = workspace / "evidence" / os.environ["PACKET"]
up = workspace / "prior" / os.environ["PRIOR"]
out = workspace / "results"
out.mkdir(exist_ok=True)
report = {key.lower(): os.environ[key] for key in
          ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "UPSTREAM", "FORMAL", "MATHLIB", "LEAN_COMMIT"]}
report.update(accepted=False, commands=[], sources={}, axioms={})
pins = {"W18Counting": "008f73a0ef3c10597af0558afbf8205ce286ae2f",
        "W18Bridge": "c3b48f18a980e940cafc70ed9b4f0b9baba965a6",
        "W18Sidon": "e4c161c909e9bc67c94f62cb703354b4e999130f"}
new_modules = ["OddSidon", "construction/AffineHost", "spectral/SixthMomentArithmetic",
               "spectral/LeaveCutArithmetic", "Review"]
allowed = {"propext", "Classical.choice", "Quot.sound"}


def save():
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def record(label, *command):
    p = subprocess.run(command, cwd=formal, capture_output=True)
    for stream in ("stdout", "stderr"):
        (out / (label + "." + stream)).write_bytes(getattr(p, stream))
    report["commands"].append({"label": label, "argv": command, "cwd": str(formal),
                               "exit": p.returncode, "stdout": label + ".stdout", "stderr": label + ".stderr"})
    save()
    sys.stdout.buffer.write(p.stdout)
    sys.stderr.buffer.write(p.stderr)
    p.check_returncode()
    return p.stdout.decode()


def source(path, pin=None):
    raw = path.read_bytes()
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if pin is not None and blob != pin:
        raise ValueError("Incorrect immutable input for " + path.name)
    report["sources"][path.name] = {"git_blob": blob, "sha256": hashlib.sha256(raw).hexdigest()}
    return raw.decode()


def main():
    source(packet / "RegisteredReduction.lean", "85dabc01ee22d333069987f3206526bf4604fbbd")
    report["lean_version"] = record("version", "lean", "--version").strip()
    if report["lean_commit"] not in report["lean_version"]:
        raise ValueError("Unexpected Lean build")
    record("imports", "lake", "build", "FormalConjecturesForMathlib.Combinatorics.Basic",
           "FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey")
    library = formal / ".lake/build/lib/lean"
    library.mkdir(parents=True, exist_ok=True)
    for filename in [*pins, *new_modules]:
        name = Path(filename).name
        path = (up if name in pins else packet) / (filename + ".lean")
        raw = source(path, pins.get(name))
        flags = ["-DautoImplicit=false"]
        if name not in pins:
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", raw):
                raise ValueError("Unapproved keyword in " + filename)
            flags.append("-DwarningAsError=true")
        shutil.copyfile(path, formal / (name + ".lean"))
        record(name, "lake", "env", "lean", *flags, "-o", str(library / (name + ".olean")), name + ".lean")
    review = (out / "Review.stdout").read_text()
    names = re.findall(r"^#print axioms ([\w.]+)$", (packet / "Review.lean").read_text(), re.M)
    if len(set(names)) != 18 or len(names) != 18:
        raise ValueError("Expected eighteen distinct declarations")
    for name in names:
        pattern = re.escape("'" + name + "'") + r" (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, review))
        if len(matches) != 1:
            raise ValueError("Missing or ambiguous declaration report: " + name)
        axioms = {t.strip() for t in (matches[0].group(1) or "").split(",") if t.strip()}
        if not axioms <= allowed:
            raise ValueError("Unapproved axioms: " + str(axioms - allowed))
        report["axioms"][name] = sorted(axioms)
    report["accepted"] = True


try:
    main()
except Exception as error:
    report["error"] = str(error)
    raise
finally:
    save()
