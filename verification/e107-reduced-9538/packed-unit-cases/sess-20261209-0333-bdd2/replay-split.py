"""Compile 101 independent kernel obligations and their exact original corollary."""
import concurrent.futures
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def check(module):
    evidence = []
    for name, command in ((module, ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", module+".olean", module+".lean"]),
                          (module+".kernel", ["leanchecker","--verbose",module])):
        start = time.monotonic()
        with open(name+".log","w") as file:
            result = subprocess.run(command,stdout=file,stderr=subprocess.STDOUT)
        evidence.append({"command":command, "exit":result.returncode, "seconds":round(time.monotonic()-start,3), "output":Path(name+".log").read_text(errors="replace")})
        if result.returncode: break
    return {"source_sha256":sha(module+".lean"),"checks":evidence,"olean_sha256":sha(module+".olean") if len(evidence)==2 and evidence[-1]["exit"]==0 else None}

def close_module():
    original=Path("PackedUnitCases.lean").read_text()
    first=original.index("private theorem holds_unit")
    suffix=original[first:]
    witnesses=[f"witness{i:03}" for i in range(101)]
    imports="".join(f"import PackedWitness{i:03}\n" for i in range(101))
    defs=imports+"\nnamespace E107.PackedUnitCases\nopen Fleet107\n"
    # Construct the exact same list using the independently checked constants.
    witness_list="["+", ".join(witnesses)+"]"
    defs+="private theorem witnesses_exact : zeroCases = "+witness_list+" := by rfl\n"
    defs+="set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\ntheorem all_checked : zeroCases.length = 101 ∧\n    zeroCases.all (fun c => decide (result c.word c.parents = empty)) = true := by\n  constructor\n  · rfl\n  · rw [witnesses_exact]\n    simp only [List.all_cons, List.all_nil, "+", ".join(f"checked{i:03}" for i in range(101))+", decide_true, Bool.and_self]\n"
    Path("PackedAll.lean").write_text(defs+"\n"+suffix)

def run():
    close_module()
    modules=["CoreTraceAndFleet","PackedDefinitions"]+[f"PackedWitness{i:03}" for i in range(101)]
    result={"start":utc(),"lean":subprocess.check_output(["lean","--version"],text=True).strip(), "source_sha256":sha("PackedUnitCases.lean"),"source_commit":"5fefbeb63f7ea739a4251fd308abdab91d36c05b","source_directory":"verification/e107-reduced-9538/packed-unit-cases","modules":{}}
    def save():
        path = Path("split-receipt.tmp")
        path.write_text(json.dumps(result,indent=2)+"\n")
        path.replace("split-receipt.json")
    for m in modules[:2]:
        result["modules"][m]=check(m)
        save()
        if not result["modules"][m]["olean_sha256"]: return 1
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        futures={pool.submit(check,m):m for m in modules[2:]}
        for fut in concurrent.futures.as_completed(futures):
            result["modules"][futures[fut]]=fut.result()
            save()
    for m in modules[2:]:
        if not result["modules"][m]["olean_sha256"]:
            result["modules"][m]=check(m)
            save()
            if not result["modules"][m]["olean_sha256"]:return 1
    result["modules"]["PackedAll"]=check("PackedAll")
    result["finished"]=utc()
    save()
    return 0 if result["modules"]["PackedAll"]["olean_sha256"] else 1

if __name__=="__main__":
    sys.exit(run())
