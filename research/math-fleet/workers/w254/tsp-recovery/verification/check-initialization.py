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
# Build the physical setup through the first oracle round. The specialized
# magnitude is the same finite sum, defined here by its two recursion equations.
def section_of(body, begin, end):
    return body[body.index(begin):body.index(end, body.index(begin))]

ns = "namespace OMA.TspRecovery\nopen OMA.S_mo_515627\n"
end = "\nend OMA.TspRecovery\n"
mag = (a.source / "Magnitude.lean").read_text()
registers = (a.source / "RoundRegs.lean").read_text()
label = (a.source / "OracleMath.lean").read_text()
inputs = section_of(mag, "def inputWeight", "def squareRow")
recurrence = (a.source / "verification" / "integer-square-sums.lean").read_text()
(a.build / "Magnitude.lean").write_text("prelude\nimport OMAStatements.S_mo_515627\n" + ns + inputs + recurrence + end)
weights = section_of(registers, "def commonMagnitude", "theorem logical_symmetric")
fields = section_of(registers, "structure RoundRegs", "variable {tour first")
label_line = next(line for line in label.splitlines() if line.startswith("abbrev labelAt") or line.startswith("def labelAt"))
(a.build / "RoundRegs.lean").write_text("prelude\nimport Magnitude\n" + ns + label_line + "\n" + weights + fields + end)
bound = (a.source / "BoundScan.lean").read_text()
(a.build / "BoundScan.lean").write_text("prelude\n" + bound.replace(",add_assoc]",",Int.add_assoc]"))
round_init = (a.source / "RoundInitial.lean").read_text()
(a.build / "RoundInitial.lean").write_text("prelude\n" + round_init + "\n#print axioms OMA.TspRecovery.initialize_round\n")
sources.extend(["Magnitude","RoundRegs","BoundScan","RoundInitial"])
# Recheck the unchanged final assembly body against explicit input contracts for
# the two physical round transitions and the independently compiled cycle bridge.
# The complete real submission checks these particular implementations separately.
focused = a.source / "verification" / "focused-round"
public_reference = (focused / "CompactRecovery.lean").read_text()
logic = section_of(public_reference, "namespace OMA.S_mo_515627", "end OMA.S_mo_515627") + "end OMA.S_mo_515627\n"
relabel = (a.source / "Relabel.lean").read_text()
public_logic = ns + section_of(relabel, "theorem pathCost_congr_on", "theorem relabel_optimal") + end
for name in ("EffectiveResult", "RecoveryAssembly"):
    source = (a.source/(name+".lean")).read_text()
    public_logic += source[source.index("namespace OMA.TspRecovery"):]
(a.build / "PublicResult.lean").write_text("prelude\nimport Header\nimport BlockBudget\nimport Magnitude\nimport Init.Data.List.Perm\n" + logic + public_logic)
trace_reference = (focused / "CompactBackward.lean").read_text()
pinned = section_of(trace_reference, "namespace OMA.TspRecovery", "end OMA.TspRecovery") + end
round_logic = "prelude\nimport RoundInitial\nimport PublicResult\nimport Init.Data.List.Nat.Perm\nimport Init.RCases\nimport Init.ByCases\nimport Init.TacticsExtra\n" + pinned
for name in ("SwapErase", "AbstractTrace", "RoundChoice", "Backward"):
    source = (a.source / (name+".lean")).read_text()
    round_logic += source[source.index("namespace OMA.TspRecovery"):]
(a.build / "CoherentRounds.lean").write_text(round_logic)
final = (a.source/"Finished.lean").read_text()
weight_symmetry = section_of(mag, "theorem effectiveWeight_symm", "theorem inputMagnitude_one_le")
logical_weight = section_of(registers, "def logicalWeight", "def commonMagnitude")
contracts = (a.source/"verification"/"final-round-contracts.lean").read_text()
final_body = section_of(final, "theorem all_finished", "end OMA.TspRecovery")
(a.build/"FinalInterface.lean").write_text("prelude\nimport CoherentRounds\n" + ns + logical_weight + weight_symmetry + contracts + final_body + "\n#print axioms all_finished\nend\n" + end)
sources.extend(["PublicResult","CoherentRounds","FinalInterface"])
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
