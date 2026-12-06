"""Stage exact proven sources on the current canonical head and run its original linter."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

worker, canonical, packet = (Path(s).resolve() for s in sys.argv[1:])
lane = os.environ["LANE"]
if lane not in {"six", "near", "shell"}:
    raise ValueError("unknown current stock lane")
def sha(data):
    return hashlib.sha256(data).hexdigest()
def git(*args):
    return subprocess.check_output(["git", "-C", str(canonical), *args]).decode().strip()
def object_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
def write(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(data)

if git("rev-parse","HEAD") != "bbd1ff72257fd739efdf84854cfee802ed064d1f":
    raise ValueError("incorrect canonical commit")
if git("rev-parse","HEAD:tools/check.sh") != "6098833f653126b3398d5827a352e3c171291b22" or git("rev-parse","HEAD:tools/lint.py") != "1de1860775096b64aa201a05483e73a5b8309d61":
    raise ValueError("canonical checker provenance differs")
whole = json.loads((worker/"publication/all-distances.json").read_bytes())["rows"]
accepted = [whole[i] for i in [0,1,2,8,9,10]]
guard = json.loads((worker/"publication/six-file-pr-preflight.json").read_bytes())
if [r["path"] for r in guard["files"]] != [r["path"] for r in accepted]:
    raise ValueError("the six original check receipts have other paths")
for row, old in zip(accepted,guard["files"]):
    raw = (worker/row["source"]).read_bytes()
    if (sha(raw) != row["sha256"] or len(raw)!=row["bytes"] or object_id(raw)!=row["blob"] or
            old["sha256"]!=row["sha256"] or old["blob"]!=row["blob"]):
        raise ValueError("previous clean proof changed: " + row["path"])
    write(packet/"files"/row["path"], raw)
rows = list(accepted)
if lane == "six":
    selected = [r["path"] for r in rows]
else:
    geometry = json.loads((worker/"checker/shared-geometric-files.json").read_bytes())["files"]
    if len(geometry)!=41 or len({r["path"] for r in geometry})!=41:
        raise ValueError("expected all 23 graph regions and their 18 binary reductions")
    rows.extend(geometry)
    if lane == "near":
        root = next(r for r in geometry if r["distance"] == 3 and r["kind"]=="reduction")
        leaf = max((r for r in geometry if r["distance"]<=4 and r["kind"]=="proof"), key=lambda r:r["rows"])
    else:
        root = next(r for r in geometry if r["distance"] == 6 and r["kind"]=="reduction")
        leaf = max((r for r in geometry if r["distance"]>=5 and r["kind"]=="proof"), key=lambda r:r["rows"])
    selected = [root["path"],leaf["path"]]
for r in rows:
    p = r["path"]
    raw = (packet/"files"/p).read_bytes()
    if len(raw)!=r["bytes"] or sha(raw)!=r["sha256"] or len(raw)>524288:
        raise ValueError("source differs: " + p)
    if (canonical/p).exists():
        raise ValueError("frozen canonical path is occupied: " + p)
    write(canonical/p,raw)
for r in rows:
    p = r["path"]
    lint = subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",p,"data/catalog.json"],
                          cwd=canonical,capture_output=True)
    write(packet/(Path(p).stem+"-lint.json"),lint.stdout)
    if lint.returncode or json.loads(lint.stdout).get("ok") is not True:
        raise ValueError("upstream linter rejected "+p+": "+lint.stdout.decode("utf8","replace")[-2400:])
(packet/"sha256.txt").write_text("".join(r["sha256"]+"  "+r["path"]+"\n" for r in rows))
(packet/(lane+".txt")).write_text("\n".join(selected)+"\n")
print("W402_CURRENT_STOCK_INPUT", lane, len(rows), selected, flush=True)
