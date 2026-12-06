"""Stage either the repaired whole distance-six proof or its two complementary diagram cases."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

worker, canonical, packet = (Path(arg).resolve() for arg in sys.argv[1:])
plan = json.loads((worker/"checker/d6-interface-stock.json").read_bytes())
lane = os.environ["LANE"]
chosen = plan["variants"][lane]
def git(*args):
    return subprocess.check_output(["git","-C",str(canonical),*args],text=True).strip()
if git("rev-parse","HEAD") != plan["base"]["head"]:
    raise ValueError("unexpected canonical base")
for entry in plan["base"]["inputs"]:
    if git("rev-parse","HEAD:"+entry["path"]) != entry["blob"]:
        raise ValueError("checker or canonical prerequisite changed")
rows = plan["prior_signed_reductions"] + chosen
if len(set(r["path"] for r in rows)) != len(rows):
    raise ValueError("duplicate staged declaration")
if lane == "partition":
    root = Path(chosen[0]["path"]).stem
    if {Path(x["path"]).stem for x in chosen[1:]} != {root+".H1",root+".H2"}:
        raise ValueError("the two diagram cases do not cover the registered split")
    if sum(x["rows"] for x in chosen[1:])!=1049 or sum(x["extensions"] for x in chosen[1:])!=16960:
        raise ValueError("the case partition omitted an original choice")
checksums=[]
for row in rows:
    path=row["path"]
    raw=(worker/row["source"]).read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if len(raw)!=row["bytes"] or len(raw)>524288 or digest!=row["sha256"] or hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()!=row["blob"]:
        raise ValueError("source mismatch: "+path)
    if (canonical/path).exists():
        raise ValueError("canonical target changed: "+path)
    for target in (packet/"files"/path,canonical/path):
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(raw)
    checksums.append(digest+"  "+path)
for row in rows:
    path=row["path"]
    run=subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",path,"data/catalog.json"],cwd=canonical,capture_output=True)
    (packet/(Path(path).stem+"-lint.json")).write_bytes(run.stdout)
    result=json.loads(run.stdout)
    if run.returncode or not result["ok"] or result["file"]!=path:
        raise ValueError("ordinary canonical lint rejected "+path)
(packet/"sha256.txt").write_text("\n".join(checksums)+"\n")
(packet/(lane+".txt")).write_text("\n".join(r["path"] for r in chosen)+"\n")
print("W402_CORRECTED_DISTANCE_SIX "+json.dumps({"base":plan["base"]["head"],"lane":lane,"checked":chosen}),flush=True)
