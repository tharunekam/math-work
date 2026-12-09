"""Check pinned six-term Fibonacci residue and common-divisor proofs."""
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
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
sources = {"NearDifference":proof/"research/math-fleet/workers/w47/runs/a154258/shift-difference/NearDifference.lean",
 "PatternReduction":proof/"research/math-fleet/workers/w47/runs/a154258/analysis/PatternReduction.lean",
 "SeparatedProgressions":local/"SeparatedProgressions.lean","SixInfiniteFamilies":local/"maximum-common-prime/SixInfiniteFamilies.lean"}
sources["Positive"] = proof/"research/math-fleet/workers/w47/runs/a154258/positive/Positive.lean"
for module in ("FibonacciZeroRank", "SixStepPolynomial", "SixPrimeRank", "CompositeRankClasses"):
    sources[module] = local / "maximum-common-prime/large" / (module+".lean")
targets=["CompositeRankClasses", "SixPrimeRank"]
if "--unbounded-odd" in sys.argv[1:]:
    sources["UnboundedOddSix"] = local/"maximum-common-prime/large/UnboundedOddSix.lean"
    targets = ["UnboundedOddSix"]
if "--modular-and-offset" in sys.argv[1:]:
    for module in ("UnboundedOddSix", "ModularOddSix", "OffsetGcd"):
        sources[module] = local/"maximum-common-prime/large"/(module+".lean")
    targets.extend(("UnboundedOddSix", "ModularOddSix", "OffsetGcd"))
expected_source_hashes = {
    "NearDifference": "092bab7ee41126d42e174ad4f959330977a0a37833ad053d5865ba9dbbc0b195",
    "PatternReduction": "5b339535513d7d5dea1f1d62b52f5dd9fb48a6d760b67c7f3da7a1957c4a1eae",
    "Positive": "658835608e9c5d1efb4675d08025074c6ee3b8352c839f3c0bc71528696c926d",
    "SeparatedProgressions": "287c84a345206200b37aa301747ff54fa36af52fa9b13cde2816248c5471d2ac",
    "SixInfiniteFamilies": "8bec671dcd2360d7f8524eee179d5e7cd774f363b9b1794abd07ec946604e5b5",
    "FibonacciZeroRank": "db4996bfcc53e7cd764237df209aa11eb5cc48aa9e0ead32579bdd85e4980560",
    "SixStepPolynomial": "03cc766e2d328066a1584c013b30edb88f659f3de29abf1b6567e8b8dcc5c3bc",
    "SixPrimeRank": "019463d4c678f17ad15dc4ae22bc51ad916b40774a20edc68ae17c55797fdb2d",
    "CompositeRankClasses": "b2dab3d1fc68e2e091547dc0a1abffaa4333bfba3f985fe898242e826d6d672f",
    "UnboundedOddSix": "e40d49e63b97974afc7236710f156d2bce15ccb90fd37b40439e8d5a53f664e9",
    "ModularOddSix": "056c60bb45888bf384d964b7f3f4bbfab233e58f652baf52878e9ad51bd242c3",
    "OffsetGcd": "25c8db2cbf83b0d406481ca75b07d980832564ae538d47f0286f93b2cf1d64a8"
}
for name, expected_hash in expected_source_hashes.items():
    if name in sources:
        assert hashlib.sha256(sources[name].read_bytes()).hexdigest() == expected_hash, name
deps = {}
def visit(name):
    if name in deps:
        return
    imports = re.findall(r"^import\s+(\w+)\s*$",sources[name].read_text(),re.M)
    deps[name]={p for p in imports if p in sources}
    for p in deps[name]: visit(p)
for target in targets: visit(target)
assert set(deps) == set(sources)
if "--modular-and-offset" in sys.argv[1:]:
    export_count = sum(len(re.findall(rb"^#print axioms\s+([\w.]+)\s*$", sources[name].read_bytes(), re.M)) for name in deps)
    assert len(deps) == 12 and export_count == 44, (len(deps), export_count)
olean=formal/".lake/build/lib/lean"
olean.mkdir(parents=True,exist_ok=True)
for name in deps:
    shutil.copyfile(sources[name],formal/(name+".lean"))
def compile_one(name):
    data=sources[name].read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",data)
    cmd=["lake","env","lean","-DwarningAsError=true","-o",str(olean/(name+".olean")),name+".lean"]
    proc=subprocess.run(cmd,cwd=formal,encoding="utf-8",errors="replace",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    exports=re.findall(rb"^#print axioms\s+([\w.]+)\s*$",data,re.M)
    audit={}
    if proc.returncode==0:
        for raw in exports:
            thm=raw.decode()
            all_rows=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",proc.stdout,re.S)
            rows=[row for row in all_rows if row[0] == thm or row[0].endswith("."+thm)]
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
with ThreadPoolExecutor(max_workers=4) as pool:
    while waiting or tasks:
        for name in sorted(waiting):
            if not deps[name]<=done.keys(): continue
            if any(not done[d] for d in deps[name]):
                done[name]=False
                waiting.remove(name)
            elif len(tasks)<4:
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
