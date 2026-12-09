"""Regenerate the color codes from each unique 10-line fixture and verify all kernel certificates."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys
import time

root = Path.cwd()
lean = Path(sys.argv[1]).resolve()
stage = root / "evidence"
stage.mkdir(exist_ok=True)
env = {**os.environ, "LEAN_PATH": str(stage)}
rows_file = root / "w632-census/research/math-fleet/workers/w9061632/verification/census/models-10.json"
raw = subprocess.check_output(["git","-C","w632-census","show","HEAD:research/math-fleet/workers/w9061632/verification/census/models-10.json"])
assert sha256(raw).hexdigest() == "616d98dfda6de14fcb3fef2fe02246f122ed9aa79a4e28810254573174e1b56e"
rows = json.loads(raw)
assert len(rows) == len({tuple(x) for x in rows}) == 5401
allowed = {"propext","Classical.choice","Quot.sound"}

def call(stem, args):
    started = time.monotonic()
    command = [str(lean), "-j1", *args]
    result = subprocess.run(command, cwd=stage, env=env, capture_output=True)
    (stage/(stem+".stdout")).write_bytes(result.stdout)
    (stage/(stem+".stderr")).write_bytes(result.stderr)
    meta = {"argv":command,"exit":result.returncode,"seconds":round(time.monotonic()-started,3)}
    (stage/(stem+".receipt.json")).write_text(json.dumps(meta,indent=2)+"\n")
    if result.returncode:
        print(result.stdout.decode(errors="replace")[-6000:], result.stderr.decode(errors="replace"), flush=True)
    result.check_returncode()
    return result.stdout.decode()

def check(module):
    raw = call(module,["-DwarningAsError=true","-DElab.async=false","--json","-o",module+".olean",module+".lean"])
    for line in raw.splitlines():
        item = json.loads(line)
        assert item["severity"]=="information", item
        msg = item["data"]
        if "depends on axioms: [" in msg:
            assert set(msg.split("depends on axioms: [",1)[1].split("]",1)[0].split(", "))<=allowed
    return raw

for mod in ("E19Packed","E19FastPacked","E19Greedy","E19GreedyStream"):
    source = subprocess.check_output(["git","show","HEAD:research/math-fleet/workers/w9061618/research/"+mod+".lean"])
    (stage/(mod+".lean")).write_bytes(source)
    if mod != "E19GreedyStream":
        check(mod)

(stage/"models.txt").write_bytes(("".join(" ".join(map(str,m))+"\n" for m in rows)).encode())
report = call("greedy",["--run","E19GreedyStream.lean","models.txt","codes.txt"])
assert "models=5401 colored=5401 greedy_failures=0 incidence_blocks=298222" in report
codes = (stage/"codes.txt").read_text().splitlines()
normalized = ("\n".join(codes)+"\n").encode()
assert sha256(normalized).hexdigest()=="40519919475c9aa9758f1e1d06896cc6b788e9182ee0e786c136436abfdb018d"
codes = [s.split() for s in codes]
assert len(codes)==len(rows) and all(int(s[0])==i and s[1].isdigit() for i,s in enumerate(codes))
done = []
for offset in range(0,len(rows),64):
    hi=min(offset+64,len(rows))
    module = f"E19TenChunk{offset//64:02}"
    lines = ["import E19FastPacked","","namespace E19Packed.Ten","set_option maxRecDepth 100000","set_option maxHeartbeats 0",""]
    expected=[]
    for lo in range(offset,hi,32):
        name=f"rows{lo}"
        lines.append(f"def {name} : List (List Nat × Nat) := [")
        lines.append(",\n".join("  (["+",".join(map(str,rows[i]))+"],"+hex(int(codes[i][1]))+")" for i in range(lo,min(lo+32,hi))))
        lines.extend(["]","",f"theorem {name}_checked : {name}.all (good 13) = true :=",f"  Fast.all_good 13 {name} (by decide +kernel)",f"#print axioms {name}_checked",""])
        expected.append("E19Packed.Ten."+name+"_checked")
    lines.append("end E19Packed.Ten")
    source=("\n".join(lines)+"\n").encode()
    (stage/(module+".lean")).write_bytes(source)
    stdout=check(module)
    for theorem in expected:
        assert "'"+theorem+"' depends on axioms: [" in stdout
    done.append({"module":module,"rows":[offset,hi],"sha256":sha256(source).hexdigest(),"declarations":expected})
    print("VERIFIED",module,"rows",offset,hi,flush=True)
    (stage/"completed.json").write_text(json.dumps(done,indent=2)+"\n")
assert sum(r["rows"][1]-r["rows"][0] for r in done)==5401
print("ACCEPTED_ALL_RANK_TEN",5401,298222,flush=True)
