"""Resume disjoint physical native cases, committing only newly verified ranges."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

REPO = Path.cwd()
OUT = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing"
BRANCH = "research/math-fleet/w102"
NATIVE = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap"
SIGNED = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing"
DOMAIN_SHA = "4b2b086d3c9c7bd6fb675d1632caf8c828d672c37a90ace7c942dbaf83006912"
RAW_MASK = "956a754fee963bbf01c4795194cee9f7db2570009b4dff1a2ea230b5ddf9c7ae"
WORK = Path(os.environ["RUNNER_TEMP"]) / ("unique-native-" + sys.argv[1])
WORK.mkdir(exist_ok=True)
lane = int(sys.argv[1])
assert os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH and 0 <= lane < 6
trigger = os.environ["GITHUB_SHA"]
digest = lambda data: hashlib.sha256(data).hexdigest()

def git(*args, data=None, env=None, allowed=False):
    p = subprocess.run(["git",*args],cwd=REPO,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env)
    if p.returncode and not allowed: raise RuntimeError(p.stderr.decode(errors="replace")[-1200:])
    return p.returncode,p.stdout

def obj(spec): return git("show",spec)[1]
def sha(spec): return git("rev-parse",spec)[1].decode().strip()
def current():
    git("fetch","--no-tags","--depth=1","--filter=blob:none","origin","refs/heads/"+BRANCH)
    return sha("FETCH_HEAD")

def exists(head,path):
    return git("cat-file","-e",head+":"+path,allowed=True)[0] == 0

def checked(data,lo,hi):
    value=json.loads(data)
    assert value["start"]==lo and value["end"]==hi and value["global_signed_sha256"]==RAW_MASK
    assert [v["index"] for v in value["results"]]==list(range(lo,hi))
    for row in value["results"]:
        original=catalogue[row["index"]]
        assert row["host"]==[original["support"],original["id"]]
        assert row["uniquely_forcing"]==original["uniquely_implied_by"]
        if row["terminal"] or row["implied"]: assert row.get("proof") is not None
    return value

def publish(contents,path,lo,hi):
    for _ in range(18):
        head=current()
        if exists(head,path):
            prior=obj(head+":"+path)
            assert checked(prior,lo,hi)["results"]==checked(contents,lo,hi)["results"]
            return
        idx=WORK/"temporary-index"
        if idx.exists():idx.unlink()
        env=dict(os.environ,GIT_INDEX_FILE=str(idx))
        git("read-tree",head,env=env)
        blob=git("hash-object","-w","--stdin",data=contents)[1].decode().strip()
        git("update-index","--add","--cacheinfo","100644,"+blob+","+path,env=env)
        tree=git("write-tree",env=env)[1].decode().strip()
        message=f"MO-460505 W102 verify {hi-lo} unique native host cases [{lo},{hi})"
        new=git("commit-tree",tree,"-p",head,data=(message+"\n").encode())[1].decode().strip()
        changes=git("diff-tree","--no-commit-id","-r","--name-only",head,new)[1].decode().splitlines()
        assert changes==[path]
        if not git("push","origin",new+":refs/heads/"+BRANCH,allowed=True)[0]:
            print(f"{lo}..{hi} published at {new}",flush=True)
            return
        time.sleep(2)
    raise RuntimeError("unable to publish after eighteen nonforce refreshes")

req_path=sys.argv[2]
assert re.fullmatch(re.escape(OUT)+r"/requests/[a-z0-9-]+\.json",req_path)
request=json.loads(obj(trigger+":"+req_path))
assert request["domain_sha256"]==DOMAIN_SHA and request["first_hosted"]==8 and request["end"]==6046
reference=request["native_science_commit"]
assert re.fullmatch(r"[0-9a-f]{40}",reference)
git("fetch","--depth=1","--no-tags","--filter=blob:none","origin",reference)
files={"host.mjs":NATIVE+"/native-1553-marked-physical/verify-coordinate-28-point.mjs","rebuild.mjs":NATIVE+"/rebuild-scoped-native-tables.mjs","cfg.json":NATIVE+"/native-short-equivalences-and-1996.json","original-solve.mjs":SIGNED+"/solve.mjs","original-verify.mjs":SIGNED+"/verify.mjs","native-36-after-seven-fragment-obstructions.json":NATIVE+"/native-36-after-seven-fragment-obstructions.json"}
for file,path in files.items(): (WORK/file).write_bytes(obj(reference+":"+path))
for file in ("identify-native-singletons.mjs","sweep-unique-native-gluing.mjs","independent-kernel.mjs"):
    data=obj(trigger+":"+OUT+"/"+file)
    assert digest(data)==request["sources_sha256"][file]
    (WORK/file).write_bytes(data)
subprocess.run(["node","identify-native-singletons.mjs","cfg.json","native-36-after-seven-fragment-obstructions.json","host.mjs","rebuild.mjs","single-native.json"],cwd=WORK,check=True)
corpus=(WORK/"single-native.json").read_bytes()
assert digest(corpus)==DOMAIN_SHA
catalogue=json.loads(corpus)["cases"]
assert len(catalogue)==6046
start_time=time.monotonic()
for block,lo in enumerate(range(8,6046,32)):
    if block%6!=lane:continue
    hi=min(6046,lo+32)
    path=OUT+f"/results/{lo:04d}-{hi:04d}.json"
    head=current()
    if exists(head,path):
        checked(obj(head+":"+path),lo,hi)
        continue
    if time.monotonic()-start_time>135*60:
        print("retaining genuine committed ranges for next request",flush=True)
        break
    file=WORK/f"interval-{lo}-{hi}.json"
    subprocess.run(["node","--max-old-space-size=600","sweep-unique-native-gluing.mjs",str(lo),str(hi),str(file)],cwd=WORK,check=True,timeout=25*60)
    result=checked(file.read_bytes(),lo,hi)
    result["provenance"]={"science":reference,"source":trigger,"run":os.environ["GITHUB_RUN_ID"],"lane":lane,"domain_sha256":DOMAIN_SHA}
    publish((json.dumps(result,separators=(",",":"))+"\n").encode(),path,lo,hi)
