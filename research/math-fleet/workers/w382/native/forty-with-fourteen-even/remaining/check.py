"""Prove the complete upper bound for one physical prefix and audit its attaining board."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"seed7576119"))
from part import prove
from project import SOURCES, VERSION, prepare

key = int(sys.argv[1])
worker,prior,exe,build,output,plan_path = [Path(x).resolve() for x in sys.argv[2:]]
plan = json.loads(plan_path.read_bytes())
assert key == plan["parity_prefix"] and key != 7576119
stock,meta,original_hash,records = prepare(worker,prior,exe,build,output)
def exception():
    shutil.copyfile(HERE/"FourteenExceptions.lean",build/"FourteenExceptions.lean")
    stock.kernel(build,"FourteenExceptions")

chunks,pages,nodes = prove(plan,stock,build,exception)
namespace = f"Erdos142Interval90.WholeMask.Seed{key}"
module = f"Seed{key}"
winner = bool(plan.get("winner"))
bound = "alternatives" if winner else "upper39"
size = 40 if winner else 39
attained = f"attained{size}"
statement = "count s 0 90 ≤ 39"+(" ∨ FourteenPrefixes.StaysInside s FourteenPrefixes.winner" if winner else "")
source = f"""import {module}Bound
import InitialEven14

namespace {namespace}
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.PhysicalDecision

private theorem held {{s : Nat → Bool}} (front : FourteenPrefixes.prefix s = {key}) :
    Known s {plan['fixed']} :=
  FourteenPrefixes.known_of_prefix (key := {key}) front (by decide) (by decide +kernel)

theorem {bound} {{s : Nat → Bool}} (free : Free s 90) (front : FourteenPrefixes.prefix s = {key}) :
    {statement} :=
  entire_seed s free (held front) (by intro i hit; simp at hit)

def witness : Nat := {plan['attainer']}

theorem {attained} : ∃ s : Nat → Bool, Free s 90 ∧ FourteenPrefixes.prefix s = {key} ∧ count s 0 90 = {size} := by
  refine ⟨witness.testBit, PackedFree.sound 90 witness (by decide +kernel), ?_, ?_⟩ <;> decide +kernel

end {namespace}
"""
(build/(module+".lean")).write_text(source,encoding="utf-8",newline="\n")
stock.kernel(build,module)
audit = stock.audit(build,"Audit"+module,[(module,namespace+"."+n) for n in (bound,attained)])
verified = {"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":VERSION,
            "original_archive":meta["id"],"original_archive_sha256":original_hash,"physical_inputs":SOURCES,
            "plan_sha256":sha256(plan_path.read_bytes()).hexdigest(),"prefix":key,"sharp_bound":size,
            "attainer":plan["attainer"],"nodes":nodes,"kernel_chunks":chunks,"kernel_pages":pages,
            "commands":records,"axioms":audit,"exit_status":0}
(output/"verified.json").write_text(json.dumps(verified,indent=2)+"\n",encoding="utf-8")
shutil.copyfile(plan_path,output/f"seed{key}.json")
print(json.dumps({k:verified[k] for k in ("prefix","sharp_bound","nodes","kernel_chunks","axioms","exit_status")}))
