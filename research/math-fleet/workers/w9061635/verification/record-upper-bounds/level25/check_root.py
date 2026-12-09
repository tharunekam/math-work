"""Check the unconditional finite Wilson claims in the real registered sequence namespace."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

base=Path.cwd()
form=base/"formal"
degree=int(os.environ.get("WILSON_SUPPORT_SIZE","25"))
assert degree in {25,26}
calc=base/f"level{degree}-native"
src=base/"worker"/"research/math-fleet/workers/w9061635/verification/record-upper-bounds"
out=base/"results"/f"index{degree-1}"
out.mkdir(exist_ok=True)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def write(path,data):
    path.write_text(json.dumps(data,indent=2)+"\n")
numeric=json.loads((calc/"complete.json").read_bytes())
numeric_source = os.environ.get("NUMERIC_SOURCE_PIN", os.environ["MATH_SOURCE_PIN"])
semantic_source = os.environ["MATH_SOURCE_PIN"]
assert numeric["weight"]=={25:206145096,26:7574153}[degree] and numeric["source"]==numeric_source
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=base/"worker",text=True).strip()==semantic_source
canonical_source = subprocess.check_output(["git","rev-parse","HEAD"],cwd=base/"canonical",text=True).strip()
expected_canonical = os.environ.get("CANONICAL_PIN", "d6a95d9db605f422997542f66ec56621c49622c6")
assert canonical_source == expected_canonical
lake=subprocess.check_output(["lake","env","python3","-c",'import os; print(os.environ["LEAN_PATH"])'],cwd=form,text=True).strip()
deps=[str(out)]+(calc/"paths.txt").read_text().split(os.pathsep)+[str((form/x).resolve()) for x in lake.split(os.pathsep) if x]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(deps),LEAN_NUM_THREADS="2")
version=subprocess.check_output(["lean","--version"],text=True).strip()
expected={
    "ExplicitRecordUpper":["WilsonUpper.counts_24","WilsonUpper.upper_24","WilsonUpper.counts_25","WilsonUpper.upper_25"],
    "Level25Canonical":["Wilson25Core.no_level25_of_reject","Wilson25Core.wilson_at_24_of_search"],
    "WilsonAtTwentyFour":["Wilson25Core.wilson_at_twenty_four","Wilson25Core.maximum_through_level_24_witness",
      "Wilson25Core.all_higher_thresholds_after_24","Wilson25Core.narrowed_25_interval","Wilson25Core.threshold_24_strictly_before_25"]}
if degree==26:
    expected={"ExplicitRecordUpper":expected["ExplicitRecordUpper"],
              "Level26Canonical":["Wilson26Core.no_level26_of_reject","Wilson26Core.wilson_at_25_of_search"],
              "WilsonAtTwentyFive":["Wilson26Core.wilson_at_twenty_five","Wilson26Core.maximum_through_level_25_witness",
                    "Wilson26Core.all_higher_thresholds_after_25"]}
expected["HigherWitnessCriterion"]=["WilsonHigher.atLevel_of_wilson","WilsonHigher.atLevel_iff_wilson","WilsonHigher.registered_shape","WilsonHigher.tail_after_two"]
degree_name={25:"TwentyFour",26:"TwentyFive"}[degree]
theorem_name={25:"twenty_four",26:"twenty_five"}[degree]
expected["HigherWitnessAt"+degree_name]=["WilsonHigher.registered_witness_at_"+theorem_name]
records=[]
for m,targets in expected.items():
    original=(src/f"level{degree}" if m.startswith(("WilsonAt","HigherWitnessAt")) else src)/(m+".lean")
    shutil.copyfile(original,out/(m+".lean"))
    cmd=["lean","-j2","-M6500","-DwarningAsError=true","-o",m+".olean",m+".lean"]
    t=time.monotonic()
    cp=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    text=cp.stdout.decode("utf-8",errors="replace")
    (out/(m+".log")).write_bytes(cp.stdout)
    r={"module":m,"source_sha256":sha(original),"command":cmd,"exit":cp.returncode,"seconds":round(time.monotonic()-t,3),
       "lean":version,"stdout":text,"source_commit":semantic_source, "numeric_source_commit":numeric_source}
    records.append(r)
    write(out/"receipts.json",records)
    print(m,cp.returncode,text,flush=True)
    if cp.returncode: raise SystemExit(cp.returncode)
    assert "sorryAx" not in text
    axioms={}
    for name in targets:
        if "'"+name+"' does not depend on any axioms" in text:
            axioms[name]=[]
            continue
        hit=re.search(re.escape("'"+name+"'")+r" depends on axioms: \[([^]]*)\]",text)
        assert hit,(name,text)
        axioms[name]=[a.strip() for a in hit[1].split(",") if a.strip()]
        assert set(axioms[name])<={"propext","Classical.choice","Quot.sound"}
    r.update(axioms=axioms,object_sha256=sha(out/(m+".olean")))
    write(out/"receipts.json",records)
write(out/f"index{degree-1}-complete.json",{"formal_conjectures":"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "mathlib":"0df444a360eaa60ab8c11dca51a86af692955474","canonical":canonical_source,
      "source_commit":os.environ["MATH_SOURCE_PIN"],"prime_supports":{25:172034542,26:6812305}[degree],"candidate_multiples":numeric["weight"],
      "witness":{25:"11633946302454493380",26:"63802619805897502530"}[degree],"source_of_definitions":"OMA.S_oeis_a059958","registered_equality_index":degree-1,
      "proof_root":{25:"Wilson25Core.wilson_at_twenty_four",26:"Wilson26Core.wilson_at_twenty_five"}[degree],"receipts":records})
