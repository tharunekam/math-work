"""Stage only the geometric distance-four replacement and the ten unaffected public files."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

worker, canonical, packet=(Path(arg).resolve() for arg in sys.argv[1:])
plan=json.loads((worker/"checker/distance-four-geometric-package.json").read_bytes())
lane=os.environ["LANE"]
if lane not in plan["groups"]:
    raise ValueError("unregistered verification group")
def git(*args):
    return subprocess.check_output(["git","-C",str(canonical),*args]).decode().strip()

if git("rev-parse","HEAD")!=plan["base"]["head"]:
    raise ValueError("unexpected canonical revision")
for item in plan["base"]["inputs"]:
    if git("rev-parse","HEAD:"+item["path"])!=item["sha"]:
        raise ValueError("canonical prerequisite or checker changed")
rows=plan["unchanged"]+plan["geometric"]
if len(rows)!=21 or len({row["path"] for row in rows})!=21:
    raise ValueError("incorrect package cardinality")
if any(row["path"]==plan["original_failed_file"] for row in rows):
    raise ValueError("the failed distance-four proof conflicts with its replacement")
checksums=[]
for row in rows:
    path=row["path"]
    source=(worker/row["source"]) if "source" in row else Path("generated")/path
    raw=source.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if len(raw)!=row["bytes"] or len(raw)>524288 or digest!=row["sha256"]:
        raise ValueError("wrong candidate file: "+path)
    if "blob" in row and row["blob"]!=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest():
        raise ValueError("a previously verified Git blob changed")
    if (canonical/path).exists():
        raise ValueError("the canonical path is occupied")
    public=packet/"files"/path
    public.parent.mkdir(parents=True,exist_ok=True)
    public.write_bytes(raw)
    (canonical/path).parent.mkdir(parents=True,exist_ok=True)
    (canonical/path).write_bytes(raw)
    checksums.append(digest+"  "+path)
for row in rows:
    path=row["path"]
    result=subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",path,"data/catalog.json"],
                          cwd=canonical,capture_output=True)
    (packet/(Path(path).stem+"-lint.json")).write_bytes(result.stdout)
    lint=json.loads(result.stdout)
    if result.returncode or lint.get("ok") is not True or lint.get("file")!=path:
        raise ValueError("canonical lint rejected "+path+": "+result.stdout.decode("utf8","replace")[-400:])
(packet/"sha256.txt").write_text("\n".join(checksums)+"\n")
(packet/(lane+".txt")).write_text("\n".join(plan["groups"][lane])+"\n")
print("W402_GEOMETRIC_FOUR_INPUT",lane,len(rows),plan["groups"][lane],flush=True)
