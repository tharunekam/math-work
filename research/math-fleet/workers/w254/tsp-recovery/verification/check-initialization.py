"""Recheck concrete instruction traces over integer weights with the original transition definitions."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("statement", type=Path)
p.add_argument("source", type=Path)
p.add_argument("build", type=Path)
p.add_argument("results", type=Path)
a = p.parse_args()
a.build.mkdir(parents=True, exist_ok=True)
a.results.mkdir(parents=True, exist_ok=True)
results = a.results.resolve()
statement = a.statement.read_bytes()
identity = hashlib.sha1(b"blob " + str(len(statement)).encode() + b"\0" + statement).hexdigest()
if identity != "5cb0008beead09dd728b2e92d59ea7464e4e0940":
    raise ValueError("unrecognized registered statement")
text = statement.decode()
first = text[text.index("abbrev EdgeOracle"):text.index("def validOracle")]
machine = text[text.index("inductive Instruction"):text.index("def pathCost")]
header = '''prelude
import Init.Omega
import Init.Data.Nat.MinMax
import Init.Data.Int.DivMod
import Init.Data.Int.Lemmas
import Init.Data.List.Nat.Range
notation "ℕ" => Nat
notation "ℤ" => Int
notation "ℝ" => Int
def Function.update {A B : Type} [DecidableEq A] (f : A → B) (a : A) (v : B) (x : A) : B :=
  if x=a then v else f x

namespace OMA.S_mo_515627
'''
oma = a.build / "OMAStatements"
oma.mkdir(exist_ok=True)
core = oma / "S_mo_515627.lean"
core.write_text(header + first + machine + "\nend OMA.S_mo_515627\n")
sources = ["Execution","Forward","Loops","BlockBudget","Program","MachineAdapter",
           "ProgramBlocks","Paths","Header","Initialize"]
for name in sources:
    shutil.copyfile(a.source / (name+".lean"), a.build / (name+".lean"))
import os
env = dict(os.environ)
env["LEAN_PATH"] = str(a.build.resolve()) + (":" + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
checks = []
failed = False
for name in ["OMAStatements/S_mo_515627"] + sources:
    path = a.build / (name+".lean")
    cmd = ["lean","-j1","-DwarningAsError=true","-o",name+".olean",name+".lean"]
    check = subprocess.run(cmd, cwd=a.build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = check.stdout.decode(errors="replace")
    stem = name.rsplit("/",1)[-1]
    (results / (stem+".log")).write_text(output)
    row = {"module": name, "command": cmd, "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
           "exit": check.returncode}
    checks.append(row)
    print(name, check.returncode, output, flush=True)
    failed |= check.returncode != 0 or "sorryAx" in output
receipt = {"canonical_git_blob":identity, "runtime":subprocess.check_output(["lean","--version"],text=True).strip(),
           "weights":"integer specialization", "checks":checks}
(results/"results.json").write_text(json.dumps(receipt,indent=2)+"\n")
raise SystemExit(int(failed))
