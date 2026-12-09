"""Check exact candidate upper bounds using the previously verified, authenticated native closure."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

root = Path.cwd()
source = root/"worker"/"research/math-fleet/workers/w9061635/verification/record-upper-bounds"
previous = root/"checked"
out = root/"upper-results"
out.mkdir(exist_ok=True)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads(path.read_bytes())
def save(path,value):
    path.write_text(json.dumps(value,indent=2)+"\n",encoding="utf-8")
kernel = subprocess.check_output(["lean","--version"],text=True).strip()
assert all(t in kernel for t in ["4.33.1","arm64-apple-darwin","819816b2e0a3bf405af45ae5c7af2491d8f5bee6"]),kernel
closure = read(previous/"closure.json")
assert closure["pins"] == {"upstream":"d6a95d9db605f422997542f66ec56621c49622c6","formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53","mathlib":"0df444a360eaa60ab8c11dca51a86af692955474"}
assert closure["build_exit"] == closure["probe_exit"] == 0
for item in closure["compiled_objects"]:
    assert sha(previous/item["path"]) == item["sha256"]
numeric = read(previous/"numerical"/"complete.json")
assert numeric["nodes"] == 3407 and numeric["candidate_multiples"] == 1310494 and numeric["modules"] == len(numeric["receipts"]) == 166
assert numeric["submitted_sha256"] == "e54dc40e01772e1edfdbfa436e1c752852a2f81d8b980706009fcc0801a9a27d"
permitted = {"propext","Classical.choice","Quot.sound"}
assert set(numeric["numeric_axioms"]) <= permitted
def validate_objects(where, rows):
    for item in rows:
        assert item["exit"] == 0 and item["lean"] == kernel
        assert item["olean_sha256"] == sha(where/(item["module"]+".olean"))
        assert item["source_sha256"] == sha(where/(item["module"]+".lean"))
validate_objects(previous/"numerical",numeric["receipts"])
terminal = read(previous/"terminal"/"canonical-complete.json")
assert "OMA.solution" in terminal["axioms"] and all(set(a)<=permitted for a in terminal["axioms"].values())
validate_objects(previous/"terminal",terminal["receipts"])
formal = root/"formal"
base = subprocess.check_output(["lake","env","python3","-c",'import os; print(os.environ["LEAN_PATH"])'],cwd=formal,text=True).strip()
paths = [out,previous/"terminal",previous/"numerical",previous/"modules"]+[(formal/x).resolve() for x in base.split(os.pathsep) if x]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="2")
records = []
targets = {"ExplicitRecordUpper":["WilsonUpper.counts_24","WilsonUpper.upper_24","WilsonUpper.counts_25","WilsonUpper.upper_25"],
           "NextTwoWilsonIntervals":["WilsonUpper.next_two_threshold_intervals","WilsonUpper.exact_count_bases_above_table"],
           "Wilson25NumericCore":["Wilson25ModularSearch.check_sound","Wilson25ModularSearch.sound","Wilson25ModularSearch.branches"],
           "Level25Canonical":["Wilson25Core.no_level25_of_reject","Wilson25Core.wilson_at_24_of_search"]}
for module, names in targets.items():
    path = source/(module+".lean")
    assert not re.search(rb"(?<!\w)(?:sorry|admit|axiom|unsafe)(?!\w)",path.read_bytes())
    shutil.copyfile(path,out/path.name)
    cmd=["lean","-j2","-M6500","-DwarningAsError=true","-o",module+".olean",module+".lean"]
    start=time.monotonic()
    proc=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    stdout=proc.stdout.decode("utf-8",errors="replace")
    (out/(module+".log")).write_bytes(proc.stdout)
    item={"module":module,"source_sha256":sha(path),"source_commit":os.environ["EXACT_PIN"],"command":cmd,"lean":kernel,
          "exit":proc.returncode,"seconds":round(time.monotonic()-start,3),"stdout":stdout}
    print(module,proc.returncode,stdout,flush=True)
    records.append(item)
    save(out/"native-results.json",records)
    if proc.returncode: raise SystemExit(proc.returncode)
    assert "sorryAx" not in stdout
    audits={}
    for name in names:
        if "'"+name+"' does not depend on any axioms" in stdout:
            audits[name]=[]
            continue
        m=re.search(re.escape("'"+name+"'")+r" depends on axioms: \[([^]]+)\]",stdout)
        assert m,name
        audits[name]=[a.strip() for a in m.group(1).split(",")]
        assert set(audits[name])<=permitted
    item.update(axioms=audits,olean_sha256=sha(out/(module+".olean")))
    save(out/"native-results.json",records)
