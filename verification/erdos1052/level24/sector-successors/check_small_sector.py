"""Replay the small-sector theorem against the pinned Mathlib cache."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("research", type=Path, help="math-work checkout")
parser.add_argument("formal", type=Path, help="formal-conjectures with its Mathlib cache")
parser.add_argument("output", type=Path, help="new receipt directory")
args = parser.parse_args()
research, formal, output = (p.resolve() for p in (args.research, args.formal, args.output))
output.mkdir(parents=True, exist_ok=False)

def revision(path):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()

pins = {"formal": revision(formal), "mathlib": revision(formal / ".lake/packages/mathlib")}
assert pins == {
    "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}, pins
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
stage = "verification/erdos1052/level18-seed/stage2"
files = [f"{stage}/{m}.lean" for m in ("SeedResidues", "SeedExponent", "Power53Order")]
files.extend(f"lemmas/{m}.lean" for m in (
    "Power53DyadicPeriod", "SmallSectorDivisor", "SectorSuccessor53", "UnitarySmallSectorSuccessor",
))
commands = []
hashes = {}
receipt = {"research": revision(research), "pinned_projects": pins, "lean": version,
           "sources_sha256": hashes, "commands": commands}
def save():
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

raw_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
module_dirs = [str((formal / p).resolve()) for p in raw_path.split(os.pathsep) if p]
with tempfile.TemporaryDirectory(prefix="small-sector-") as temp:
    work = Path(temp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *module_dirs]))
    def run(args, log):
        with (output / log).open("w") as handle:
            done = subprocess.run(args, cwd=work, env=env, stdout=handle, stderr=subprocess.STDOUT)
        commands.append({"command": args, "exit": done.returncode, "output": log})
        save()
        done.check_returncode()

    for file in files:
        data = (research / file).read_bytes()
        archived = subprocess.check_output(["git", "show", "HEAD:" + file], cwd=research)
        assert data == archived, file
        hashes[file] = hashlib.sha256(data).hexdigest()
        name = Path(file).name
        (work / name).write_bytes(data)
        module = Path(name).stem
        run(["lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", name], module + ".compile.log")
    run(["leanchecker", "UnitarySmallSectorSuccessor"], "kernel.log")
    decls = ["UnitarySmallSectorSuccessor.stride_dvd", "UnitarySmallSectorSuccessor.exists_outside_prime"]
    audit = "import UnitarySmallSectorSuccessor\n" + "".join(f"#print axioms {d}\n" for d in decls)
    (work / "Audit.lean").write_text(audit)
    run(["lean", "-j1", "-DwarningAsError=true", "Audit.lean"], "axioms.log")
    report = (output / "axioms.log").read_text()
    for decl in decls:
        match = re.search("'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]", report)
        if match is None:
            assert f"'{decl}' does not depend on any axioms" in report, decl
        else:
            axioms = set(re.findall(r"[A-Za-z][A-Za-z0-9_.]*", match[1]))
            assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, (decl, axioms)
    receipt["checked_declarations"] = decls
    save()
