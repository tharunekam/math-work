"""Replay the full extremal prime-budget proofs at the exact project pins."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

proof = Path("proof").resolve()
formal = Path("formal").resolve()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
modules = proof / "research/math-fleet/workers/w47/runs/a154258/bit-prefix/four-million-shells/sharp-extrema"
def call(*args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()
source = call("git","rev-parse","HEAD",cwd=proof)
assert source == os.environ["SOURCE_PIN"]
formal_pin = call("git","rev-parse","HEAD",cwd=formal)
assert formal_pin == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib = call("git","rev-parse","HEAD",cwd=formal / ".lake/packages/mathlib")
assert mathlib == "0df444a360eaa60ab8c11dca51a86af692955474"
receipt = {"source":source,"formal":formal_pin,"mathlib":mathlib,"lean":call("lean","--version",cwd=formal),"modules":[]}
checked = ["SharpBudgetKernel"] + sorted(p.stem for p in modules.glob("Budget*Rank*.lean"))
assert len(checked) == 19 and len(set(checked)) == 19
(formal / ".lake/build/lib/lean").mkdir(parents=True,exist_ok=True)
for name in checked:
    data = (modules / (name + ".lean")).read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",data)
    (formal / (name+".lean")).write_bytes(data)
    cmd = ["lake","env","lean","-DwarningAsError=true","-o",".lake/build/lib/lean/"+name+".olean",name+".lean"]
    proc = subprocess.run(cmd,cwd=formal,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    row = {"name":name,"sha256":hashlib.sha256(data).hexdigest(),"command":cmd,"exit":proc.returncode,"stdout":proc.stdout}
    receipt["modules"].append(row)
    (out/"sharp-budget-receipt.json").write_text(json.dumps(receipt,indent=2))
    print(name,proc.returncode,proc.stdout,flush=True)
    if proc.returncode: sys.exit(proc.returncode)
    expected = ["complete"] if name=="SharpBudgetKernel" else ["exact_profile","necessary_budget"]
    for thm in expected:
        full = "A154258.SharpPrimeBudgets." + ("" if name=="SharpBudgetKernel" else name+".") + thm
        m = re.search(r"'"+re.escape(full)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",proc.stdout,re.S)
        assert m is not None,(full,proc.stdout)
        assert {s.strip() for s in (m[1] or "").split(",") if s.strip()} <= {"propext","Classical.choice","Quot.sound"}
