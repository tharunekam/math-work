"""Stage exactly one repaired finite graph proof and its accepted direct reduction."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

worker,canonical,packet=(Path(arg).resolve() for arg in sys.argv[1:])
distance=int(os.environ["DISTANCE"])
lane=os.environ["LANE"]
if lane!="listed"+str(distance) or distance not in (2,3):
    raise ValueError("unexpected, unregistered short-distance case")
root=json.loads((worker/"publication/all-distances.json").read_bytes())["rows"][0]
candidate=next(r for r in json.loads((worker/"checker/short-list-words.json").read_bytes()) if r["distance"]==distance)
rows=[(root["path"],root["sha256"],root["bytes"],(worker/root["source"]).read_bytes()),
      (candidate["path"],candidate["sha256"],candidate["bytes"],(Path("generated")/candidate["path"]).read_bytes())]
for path,digest,size,raw in rows:
    if len(raw)!=size or size>524288 or hashlib.sha256(raw).hexdigest()!=digest or (canonical/path).exists():
        raise ValueError("unexpected public source: "+path)
    for directory in (canonical,packet/"files"):
        target=directory/path
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(raw)
for path,*_ in rows:
    r=subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",path,"data/catalog.json"],cwd=canonical,capture_output=True)
    (packet/(Path(path).stem+"-lint.json")).write_bytes(r.stdout)
    if r.returncode or json.loads(r.stdout).get("ok") is not True:
        raise ValueError("stock lint rejected "+path)
(packet/"sha256.txt").write_text("".join(digest+"  "+path+"\n" for path,digest,*_ in rows))
(packet/(lane+".txt")).write_text(candidate["path"]+"\n")
print("W402_REGISTERED_LIST_INPUT",lane,candidate["sha256"],candidate["bytes"],flush=True)
