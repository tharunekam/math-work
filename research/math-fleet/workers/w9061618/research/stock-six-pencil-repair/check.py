"""Run the unchanged upstream lint and stock proof checker on one authenticated candidate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("packet",type=Path)
p.add_argument("upstream",type=Path)
p.add_argument("results",type=Path)
p.add_argument("--formal",type=Path)
args=p.parse_args()
packet=args.packet.resolve()
upstream=args.upstream.resolve()
out=args.results.resolve()
out.mkdir(parents=True,exist_ok=True)
manifest=json.loads((packet/"manifest.json").read_bytes())
relative=manifest["path"]
def git(*cmd,cwd=upstream):
    return subprocess.check_output(["git",*cmd],cwd=cwd,text=True).strip()
def check_file(path,spec):
    data=path.read_bytes()
    assert len(data)==spec["bytes"] and hashlib.sha256(data).hexdigest()==spec["sha256"],path
    blob=hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
    assert blob==spec.get("blob",spec.get("git_blob")),(path,blob)
assert git("rev-parse","HEAD")==manifest["upstreamBase"]
for path,spec in manifest["inputs"].items():
    assert git("rev-parse","HEAD:"+path)==spec["blob"],path
    check_file(upstream/path,spec)
target=upstream/relative
target.parent.mkdir(parents=True,exist_ok=True)
assert target.is_file(),relative
assert git("rev-parse","HEAD:"+relative)==manifest["git_blob"]
check_file(packet/Path(relative).name,manifest)
check_file(target,manifest)
def invoke(label,command,env=None):
    start=time.monotonic()
    command=list(map(str,command))
    (out/(label+".command")).write_text(subprocess.list2cmdline(command)+"\n")
    with (out/(label+".stdout")).open("wb") as stdout,(out/(label+".stderr")).open("wb") as stderr:
        status=subprocess.run(command,cwd=upstream,env=env,stdout=stdout,stderr=stderr).returncode
    (out/(label+".exit")).write_text(str(status)+"\n")
    (out/(label+".seconds")).write_text(str(time.monotonic()-start)+"\n")
    for suffix in ["stdout","stderr"]:
        text=(out/(label+"."+suffix)).read_text(errors="replace")
        if text:print(suffix,text[-6500:],flush=True)
    return status
(out/"checked-input.json").write_text(json.dumps({"packetGitCommit":os.environ["GITHUB_SHA"],
   "repository":manifest["upstreamRepository"],"upstream":manifest["upstreamBase"],
   "path":relative,"bits":manifest["sha256"],"blob":manifest["git_blob"],"bytes":manifest["bytes"]},indent=2)+"\n")
lint=invoke("stock-lint",[sys.executable,"-I","tools/lint.py",relative,"data/catalog.json"])
if lint: raise SystemExit(lint)
if not args.formal:raise SystemExit(0)
formal=args.formal.resolve()
assert git("rev-parse","HEAD",cwd=formal)==manifest["formalConjectures"]
assert git("rev-parse","HEAD",cwd=formal/".lake/packages/mathlib")==manifest["mathlib"]
version=subprocess.check_output(["lean","--version"],text=True)
assert manifest["lean"] in version
(out/"lean-version.txt").write_text(version)
env={**os.environ,"OMA_FC":str(formal),"OMA_CHECK_GIT_SOURCE":"1"}
status=invoke("stock-check",["bash","tools/check.sh",relative,out/"verdict.json"],env)
if (out/"verdict.json").exists():
    verdict=json.loads((out/"verdict.json").read_bytes())
    print(json.dumps(verdict,indent=2),flush=True)
else:
    raise RuntimeError("upstream proof checker exited without a verdict")
if status or verdict.get("verdict")!="accepted":raise SystemExit(status or 1)
