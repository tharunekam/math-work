"""Check the four-shift classification against the fixed upstream compiler and Mathlib."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

proof = Path("proof").resolve()
formal = Path("formal").resolve()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
local = proof/"research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/long-progressions/"
def run(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, encoding="utf-8",errors="replace", stderr=subprocess.STDOUT).strip()
source = run(proof,"git","rev-parse","HEAD")
assert source == os.environ["SOURCE_PIN"]
assert run(formal,"git","rev-parse","HEAD") == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert run(formal/".lake/packages/mathlib","git","rev-parse","HEAD") == "0df444a360eaa60ab8c11dca51a86af692955474"
version = run(formal,"lean","--version")
sources = {"NearDifference":proof/"research/math-fleet/workers/w47/runs/a154258/shift-difference/NearDifference.lean",
 "PatternReduction":proof/"research/math-fleet/workers/w47/runs/a154258/analysis/PatternReduction.lean",
 "SeparatedProgressions":local/"SeparatedProgressions.lean","SixInfiniteFamilies":local/"maximum-common-prime/SixInfiniteFamilies.lean"}
targets=["SixInfiniteFamilies"]
if "--unbounded-odd" in sys.argv[1:]:
    sources["UnboundedOddSix"] = local/"maximum-common-prime/large/UnboundedOddSix.lean"
    targets = ["UnboundedOddSix"]
if "--modular-odd" in sys.argv[1:]:
    sources["UnboundedOddSix"] = local/"maximum-common-prime/large/UnboundedOddSix.lean"
    sources["ModularOddSix"] = local/"maximum-common-prime/large/ModularOddSix.lean"
    sources["Positive"] = proof/"research/math-fleet/workers/w47/runs/a154258/positive/Positive.lean"
    targets = ["UnboundedOddSix","ModularOddSix"]
if "--step-polynomial" in sys.argv[1:]:
    sources["UnboundedOddSix"] = local/"maximum-common-prime/large/UnboundedOddSix.lean"
    sources["ModularOddSix"] = local/"maximum-common-prime/large/ModularOddSix.lean"
    sources["Positive"] = proof/"research/math-fleet/workers/w47/runs/a154258/positive/Positive.lean"
    sources["SixStepPolynomial"] = local/"maximum-common-prime/large/SixStepPolynomial.lean"
    targets = ["UnboundedOddSix","ModularOddSix","SixStepPolynomial"]
if "--rank-table" in sys.argv[1:]:
    sources["Positive"] = proof/"research/math-fleet/workers/w47/runs/a154258/positive/Positive.lean"
    sources["SixStepPolynomial"] = local/"maximum-common-prime/large/SixStepPolynomial.lean"
    sources["SixPrimeRank"] = local/"maximum-common-prime/large/SixPrimeRank.lean"
    targets = ["SixPrimeRank"]
deps = {}
def visit(name):
    if name in deps:
        return
    imports = re.findall(r"^(?:public )?import\s+(\w+)\s*$",sources[name].read_text(),re.M)
    deps[name]={p for p in imports if p in sources}
    for p in deps[name]: visit(p)
for target in targets: visit(target)
assert set(deps) == set(sources)
olean=formal/".lake/build/lib/lean"
olean.mkdir(parents=True,exist_ok=True)
for name in deps:
    shutil.copyfile(sources[name],formal/(name+".lean"))
def compile_one(name):
    data=sources[name].read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",data)
    cmd=["lake","env","lean","-DwarningAsError=true","-o",str(olean/(name+".olean")),name+".lean"]
    proc=subprocess.run(cmd,cwd=formal,encoding="utf-8",errors="replace",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    exports=re.findall(rb"^#print axioms\s+(\w+)\s*$",data,re.M)
    audit={}
    if proc.returncode==0:
        for raw in exports:
            thm=raw.decode()
            rows=re.findall(r"'([^']*\."+re.escape(thm)+r")' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",proc.stdout,re.S)
            assert len(rows)==1,(name,thm,proc.stdout)
            used={q.strip() for q in (rows[0][1] or "").split(",") if q.strip()}
            assert used<={"propext","Classical.choice","Quot.sound"},(name,thm,used)
            audit[rows[0][0]]=sorted(used)
    row={"module":name,"source":source,"sha256":hashlib.sha256(data).hexdigest(),"lean":version,"command":cmd,
         "exit":proc.returncode,"stdout":proc.stdout,"axioms":audit}
    (out/(name+".json")).write_text(json.dumps(row,indent=2))
    print(name,proc.returncode,proc.stdout,flush=True)
    return proc.returncode==0
waiting=set(deps)
tasks={}
done={}
with ThreadPoolExecutor(max_workers=2) as pool:
    while waiting or tasks:
        for name in sorted(waiting):
            if not deps[name]<=done.keys(): continue
            if any(not done[d] for d in deps[name]):
                done[name]=False
                waiting.remove(name)
            elif len(tasks)<2:
                tasks[pool.submit(compile_one,name)]=name
                waiting.remove(name)
        if tasks:
            ready,_=wait(tasks,return_when=FIRST_COMPLETED)
            for future in ready:
                name=tasks.pop(future)
                try: done[name]=future.result()
                except Exception as error:
                    print(name,repr(error),flush=True)
                    done[name]=False
        elif waiting and not any(deps[n]<=done.keys() for n in waiting):
            raise RuntimeError("circular local imports")
receipt={"source":source,"lean":version,"modules":len(deps),"passed":sum(done.values()),
         "exact_endpoints":{target:done[target] for target in targets},"failed_or_blocked":sorted(n for n in done if not done[n])}
(out/"summary.json").write_text(json.dumps(receipt,indent=2))
print(json.dumps(receipt),flush=True)
sys.exit(0 if all(done[target] for target in targets) else 1)
