"""Replay each module against the pinned canonical tile statement and audit its exports."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

source, build, receipt = map(Path, sys.argv[1:])
entries = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for module in ("SignedWeights", "BranchTables", "TileCharges", "HoleConservation", "SquareCharges", "HoleCounts",
               "ProfileSignature", "ResidualStripes", "DoubleCorner10", "PhysicalDoubleCorner10",
               "ResidualSignatures", "PhysicalResidualSignatures", "ResidualPlacement",
               "DeepResidualPlacement"):
    name = module + ".lean"
    raw = (source / name).read_bytes()
    text = raw.decode("utf-8")
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", text):
        raise ValueError(f"Proof placeholder or trust declaration in {name}")
    shutil.copyfile(source / name, build / name)
    command = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", name]
    run = subprocess.run(command, cwd=build, text=True, capture_output=True, timeout=900)
    (receipt / (module + ".stdout")).write_text(run.stdout)
    (receipt / (module + ".stderr")).write_text(run.stderr)
    prints = re.findall(r"^#print axioms ([\w.]+)", text, re.MULTILINE)
    axioms = {}
    for export in prints:
        label = export if export.startswith("PentominoSigned.") else "PentominoSigned." + export
        match = re.search("'" + re.escape(label) + r"' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
        if match:
            axioms[label] = [v.strip() for v in match[1].split(",") if v.strip()]
        elif f"'{label}' does not depend on any axioms" in run.stdout:
            axioms[label] = []
    accepted = run.returncode == 0 and len(axioms) == len(prints) and all(set(a) <= allowed for a in axioms.values())
    entries[name] = dict(command=command, source_sha256=hashlib.sha256(raw).hexdigest(),
                         exit_status=run.returncode, axioms=axioms, accepted=accepted)
    summary = dict(source_commit=os.environ["GITHUB_SHA"],
                   compiler=(receipt / "lean-version").read_text().strip(),
                   upstream_statement_blob="8e6f47db25dce111b34a67c5e5c0c7e474202d37",
                   mathlib="0df444a360eaa60ab8c11dca51a86af692955474", modules=entries)
    (receipt / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(name, run.stdout, run.stderr, flush=True)
    if not accepted:
        raise SystemExit(f"{name} failed its Lean or axiom check")
