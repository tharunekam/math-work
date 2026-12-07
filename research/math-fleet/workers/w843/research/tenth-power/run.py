"""Compile the analytic shell and the third exact finite obstruction independently."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

worker, result = map(Path,sys.argv[1:])
checker = worker / "finite-next/check.py"
git = lambda data: sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
assert git(checker.read_bytes()) == "9ff4ccb1d7adefbf26d46928973dde8ca140b359"
root = worker / "research/tenth-power"
finite = worker / "finite149/kernel"
pin = json.loads((root/"contract.json").read_bytes())
reports = {}

def kernel(family,src,expected):
    target = result / family
    target.mkdir(parents=True,exist_ok=True)
    actual = (src/"modules.txt").read_text(encoding="utf-8").splitlines()
    if actual != list(expected): raise ValueError("incorrect dependency order for "+family)
    audit = {}
    for name,row in expected.items():
        if sha256((src/(name+".lean")).read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError("source checksum mismatch: "+name)
        audit[name] = row["exports"]
    (src/"declarations.json").write_text(json.dumps(audit,indent=2)+"\n",encoding="utf-8")
    declarations = sum(map(len,audit.values()))
    proc = subprocess.run([sys.executable,"-X","utf8","-I",str(checker),str(src),
        str(target/"objects"),str(target/"receipts"),str(src/"declarations.json")])
    reports[family] = {"exit":proc.returncode,"modules":len(actual),"expected_exports":declarations}
    if proc.returncode == 0:
        success = json.loads((target/"receipts/success.json").read_bytes())
        if success != {"modules":len(actual),"theorems":declarations,"exit":0}: raise ValueError("incomplete successful check")
        rows = json.loads((target/"receipts/commands.json").read_bytes())
        assert [r["module"] for r in rows] == actual
        assert all(r["exit"] == 0 and r["source_sha256"] == expected[r["module"]]["sha256"]
            and set(r["axioms"]) == set(audit[r["module"]]) and len(r["olean_sha256"]) == 64 for r in rows)
        reports[family]["accepted_exports"] = declarations
    print("W843_ORIGINAL_FAMILY",family,json.dumps(reports[family]),flush=True)

def analytic():
    src = result / "abel/sources"
    src.mkdir(parents=True,exist_ok=True)
    for name in pin["analytic"]: shutil.copyfile(root/(name+".lean"),src/(name+".lean"))
    (src/"modules.txt").write_text("\n".join(pin["analytic"])+"\n",encoding="utf-8")
    kernel("abel",src,pin["analytic"])

def third_phase():
    src = result / "third-phase/sources"
    src.mkdir(parents=True,exist_ok=True)
    subprocess.run(["node",str(finite/"export-phase.mjs"),str(src),"0,1,2,0"],check=True)
    phase = json.loads((finite/"phase-three.json").read_bytes())
    expected = dict(pin["finite_originals"])
    for name,row in expected.items():
        shutil.copyfile(worker/"finite-next"/(name+".lean"),src/(name+".lean"))
    expected.update(phase["files"])
    assert phase["final_theorem"] in expected[phase["final"]]["exports"]
    kernel("third-phase",src,expected)

for family,run in [("abel",analytic),("third-phase",third_phase)]:
    try: run()
    except Exception as err:
        reports[family]={"exit":1,"error":repr(err)}
        print("W843_ORIGINAL_FAMILY_ERROR",family,repr(err),flush=True)
(result/"kernel-families.json").write_text(json.dumps(reports,indent=2)+"\n",encoding="utf-8")
if set(reports)!={"abel","third-phase"} or any(r["exit"] for r in reports.values()): raise SystemExit(1)
