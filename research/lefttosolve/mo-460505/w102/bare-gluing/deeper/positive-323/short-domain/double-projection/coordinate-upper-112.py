"""Run and publish the authorized upper half of the D850 conditional census."""
import argparse
import base64
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import urllib.parse
import urllib.request
import zlib

BRANCH = "research/math-fleet/w102"
SCIENCE = "b0332b6b0689902aff473858d7d212bcdc77a89c"
ROOT = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain"
PREFIX = ROOT + "/double-projection/hosted-112-224/"
SOURCE_ROWS = "268906b0a26b1a9b1d270db4359f42030176a2393d04a0b233093aed57c8b1ff"
SUBJECT = "mo-460505: W102 verify D850 hosted offset "
def digest(data):
    return hashlib.sha256(data).hexdigest()

def git(*args, input=None, check=True, env=None):
    return subprocess.run(["git", *args], input=input, capture_output=True, check=check, env=env)

def refetch():
    git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", "refs/heads/"+BRANCH)
    return git("rev-parse", "FETCH_HEAD").stdout.decode().strip()

def original_blob(head, path):
    query=urllib.parse.urlencode({"sha":head,"path":path,"per_page":2})
    url="https://api.github.com/repos/tharunekam/math-work/commits?"+query
    req=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],
          "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
    with urllib.request.urlopen(req, timeout=30) as response:
        commits=json.load(response)
    if len(commits)!=1 or not commits[0]["commit"]["message"].startswith(SUBJECT):
        raise RuntimeError("Existing checkpoint was replaced or has unknown provenance: "+path)
    return commits[0]["sha"]

def read_existing(head, path, pos, row_i, row, request_hash):
    found=git("ls-tree",head,"--",path).stdout
    if not found:
        return None
    blob=found.decode().split()[2]
    origin=original_blob(head,path)
    git("fetch","--quiet","--no-tags","--depth=1","origin",origin)
    first=git("rev-parse",origin+":"+path).stdout.decode().strip()
    if first!=blob:
        raise RuntimeError("Changed checkpoint blob: "+path)
    data=git("cat-file","blob",blob).stdout
    checkpoint=json.loads(data)
    result=checkpoint["result"]
    canonical=json.dumps(result,sort_keys=True,separators=(",",":")).encode()
    if (checkpoint["source"],checkpoint["request_sha256"],checkpoint["result_sha256"])!=(SCIENCE,request_hash,digest(canonical)):
        raise RuntimeError("Checkpoint pin mismatch: "+path)
    if (result["position"],result["row"],result["case"],result["verified"])!=(pos,row_i,row,True):
        raise RuntimeError("Checkpoint domain mismatch: "+path)
    if result["status"] not in ("bounded","excluded"):
        raise RuntimeError("Incomplete checkpoint: "+path)
    return data

def publish(path, data, pos, row_i, row, request_hash):
    blob=git("hash-object","-w","--stdin",input=data).stdout.decode().strip()
    for attempt in range(18):
        head=refetch()
        existing=read_existing(head,path,pos,row_i,row,request_hash)
        if existing is not None:
            if existing!=data: raise RuntimeError("Competing result blob: "+path)
            return "already recorded"
        with tempfile.TemporaryDirectory() as index_dir:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(index_dir)/"index"))
            git("read-tree",head,env=env)
            git("update-index","--add","--cacheinfo","100644",blob,path,env=env)
            tree=git("write-tree",env=env).stdout.decode().strip()
        result=json.loads(data)["result"]
        message=f"{SUBJECT}{pos:03d}, row {row_i}, {result['status']}"
        commit=git("commit-tree",tree,"-p",head,"-m",message).stdout.decode().strip()
        # Only a direct child of the fetched head can be published.
        if git("rev-parse",commit+"^").stdout.decode().strip()!=head:
            raise RuntimeError("Invalid new commit parent")
        changed=git("diff-tree","--no-commit-id","--name-only","-r",head,commit).stdout.decode().splitlines()
        if changed!=[path]:raise RuntimeError("Unexpected checkpoint commit paths")
        branch_ref="refs/heads/"+BRANCH
        push=git("push","--porcelain","--force-with-lease="+branch_ref+":"+head,
                 "origin",commit+":"+branch_ref,check=False)
        if push.returncode==0:return commit
        # A timeout may have occurred after acceptance. Inspect the branch before retrying.
        if attempt+1<18:time.sleep(min(1+attempt,7))
    raise RuntimeError("Publication did not obtain a W102 branch lease: "+path)

def main():
    p=argparse.ArgumentParser()
    for key in ("science","request","prepared","projector","triples","cold","checkpoints"):
        p.add_argument(key,type=Path)
    a=p.parse_args()
    req_bytes=a.request.read_bytes();rq=json.loads(req_bytes)
    if (rq["begin"],rq["end"],rq["source"],rq["worker"],rq["rows_sha256"],rq["specimen"])!=(112,224,SCIENCE,BRANCH,SOURCE_ROWS,323):
        raise ValueError("Request is outside the authorized domain")
    request_hash=digest(req_bytes)
    unit=a.science/ROOT
    archive=json.loads((unit/"signed850-complete-double-pencil.json").read_text())
    rb=zlib.decompress(base64.b64decode(archive["rows_zlib_base64"]))
    if digest(rb)!=SOURCE_ROWS:raise ValueError("Unpinned rows")
    rows=json.loads(rb);freq=Counter(x["t850"]for x in rows)
    domain=sorted(i for i,_ in archive["bounded_passes"] if freq[rows[i]["t850"]]!=1)
    assert len(domain)==224
    a.checkpoints.mkdir(parents=True,exist_ok=True)
    git("config","user.name","github-actions[bot]")
    git("config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
    for offset in range(112,224):
        i=domain[offset];row=rows[i];name=f"{offset:03d}-row-{i:03d}.json";path=PREFIX+name
        if read_existing(refetch(),path,offset,i,row,request_hash) is not None:
            print("Reused verified checkpoint",name,flush=True);continue
        cmd=[os.environ.get("PYTHON","python3"),unit/"double-projection/screen-nonunique-range.py",
             a.projector,a.triples,a.cold/"geometry45.bin",a.prepared,unit,a.checkpoints,
             "--begin",str(offset),"--end",str(offset+1)]
        subprocess.run(cmd,check=True)
        result=json.loads((a.checkpoints/name).read_text())
        assert result["row"]==i and result["case"]==row and result["verified"] is True
        assert result["status"] in ("bounded","excluded")
        signed=json.dumps(result,sort_keys=True,separators=(",",":")).encode()
        data=(json.dumps({"source":SCIENCE,"request_sha256":request_hash,"result_sha256":digest(signed),
                         "result":result},sort_keys=True,separators=(",",":"))+"\n").encode()
        commit=publish(path,data,offset,i,row,request_hash)
        print("Published",offset,i,result["status"],commit,flush=True)
if __name__=="__main__":main()
