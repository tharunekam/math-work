"""Compile the submitted Lean bytes, replay the object, and record its named axioms."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("bin", type=Path)
parser.add_argument("sources", type=Path)
parser.add_argument("receipt", type=Path)
args = parser.parse_args()
binary = args.bin.resolve()
sources = args.sources.resolve()
report = {"source_sha256": {}, "commands": []}
modules = ["ModThreeElementary", "Level24SeedArithmetic", "Level24PrimeHalves", "PrimeHalfDescent", "PrimeHalfNineteen"]
names = ["PrimeHalfDescent.halfIter_succ", "PrimeHalfDescent.first_composite_of_strike",
         "PrimeHalfDescent.first_composite", "PrimeHalfNineteen.first_composite",
         "PrimeHalfNineteen.prime_divisor_nonone", "PrimeHalfNineteen.bound_le"]
with tempfile.TemporaryDirectory(dir=args.receipt.parent) as temp:
    build = Path(temp).resolve()
    env = dict(os.environ, LEAN_PATH=str(build), PATH=str(binary) + os.pathsep + os.environ["PATH"])
    def run(*argv):
        p = subprocess.run([str(binary / argv[0]), *argv[1:]], cwd=build, env=env, capture_output=True, text=True)
        report["commands"].append({"argv": argv, "stdout": p.stdout, "stderr": p.stderr, "exit": p.returncode})
        if p.returncode:
            raise RuntimeError(f"{argv}: {p.returncode}\n{p.stdout}{p.stderr}")
        return p.stdout

    version = run("lean", "--version")
    assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    for module in modules:
        src = sources / (module + ".lean")
        dst = build / src.name
        shutil.copyfile(src, dst)
        report["source_sha256"][src.name] = hashlib.sha256(dst.read_bytes()).hexdigest()
        run("lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", src.name)
        run("leanchecker", module)
    (build / "Audit.lean").write_text("import PrimeHalfNineteen\n" + "".join("#print axioms " + n + "\n" for n in names))
    result = run("lean", "-j1", "-DwarningAsError=true", "Audit.lean")
    axioms = {}
    for name in names:
        m = re.search(re.escape("'" + name + "' depends on axioms: [") + r"([^\]]*)\]", result)
        if m:
            axioms[name] = [e.strip() for e in m[1].split(",") if e.strip()]
        elif "'" + name + "' does not depend on any axioms" in result:
            axioms[name] = []
        else:
            raise ValueError("Missing axiom report for " + name)
        assert set(axioms[name]) <= {"propext", "Classical.choice", "Quot.sound"}
    report["axioms"] = axioms
    report["verified"] = True
args.receipt.write_text(json.dumps(report, indent=2) + "\n")
