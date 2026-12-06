"""Check a disjoint set of native carriers and publish only meaningful verified results."""
import base64
import hashlib
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile
import time

BRANCH="research/math-fleet/w102"
STUDY=Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39")
AREA=Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41")
WORK=AREA/"joint-work"
def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git(*args, cwd=None, check=True):
    return subprocess.run(["git",*args],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=check)

def tip():
    git("fetch","--quiet","--depth=1","origin","refs/heads/"+BRANCH)
    return git("rev-parse","FETCH_HEAD").stdout.decode().strip()

def file_at(commit,path):
    q=git("show",commit+":"+path.as_posix(),check=False)
    if q.returncode==0:
        return q.stdout
    if b"does not exist" in q.stderr or b"exists on disk" in q.stderr:
        return None
    raise RuntimeError(q.stderr.decode())


def append(path,raw,idx,remaining):
    for attempt in range(21):
        baseline=tip()
        old=file_at(baseline,path)
        if old is not None:
            if old!=raw: raise RuntimeError("immutable range collision "+str(path))
            return
        with tempfile.TemporaryDirectory() as td:
            repo=Path(td)/"publish"
            git("worktree","add","--quiet","--detach",str(repo),baseline)
            try:
                target=repo/path
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(raw)
                git("add","--",path.as_posix(),cwd=repo)
                assert git("diff","--cached","--name-only",cwd=repo).stdout.decode().splitlines()==[path.as_posix()]
                git("-c","user.name=W102 coupled carrier census","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-qm",f"mo-460505 W102 complete coupled physical carrier {idx} and retain {remaining} pairings",cwd=repo)
                pushed=git("push","origin","HEAD:refs/heads/"+BRANCH,cwd=repo,check=False)
                if not pushed.returncode: return
                if not any(key in pushed.stderr for key in (b"fetch first",b"non-fast-forward",b"cannot lock ref",b"failed to update ref",b"expected")):
                    raise RuntimeError(pushed.stderr.decode())
            finally:
                git("worktree","remove","--force",str(repo))
        time.sleep(min(attempt+1,9)+random.random())
    raise RuntimeError("could not commit a verified range after 21 leases")


def validate(raw,record,order):
    q=json.loads(raw)
    assert (q["specimen"],q["D41"],q["native_id"],q["D1380"])==(323,1170,record["native_id"],record["D1380"])
    packed=base64.b64decode(record["status_u16le_base64"],validate=True)
    assert len(packed)==2*len(order)
    expected={tuple(case) for case,(value,) in zip(order,struct.iter_unpack("<H",packed)) if value==0}
    assert q["accepted_joint_input"]==len(expected)==record["counts"]["retained"]
    assert q["additional_positives"]>=0 and q["additional_exteriors"]>=0
    if q["root_failure"]:
        assert not q["physical_rejections"] and not q["marked_rejections"] and not q["remaining"]
        return q
    assert q["root_failure"] is None
    branches=[tuple(row["id"]) for row in q["physical_rejections"]+q["marked_rejections"]]+list(map(tuple,q["remaining"]))
    assert len(branches)==len(set(branches)) and set(branches)==expected
    assert all(row["end"] for row in q["physical_rejections"]+q["marked_rejections"])
    return q

def main():
    assert os.environ.get("GITHUB_REPOSITORY")=="tharunekam/math-work" and os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH
    lane=int(sys.argv[1]);work=Path(sys.argv[2]).resolve()
    assert 0<=lane<4
    request=json.loads((WORK/"requests/first.json").read_bytes())
    for name,expected in request["input_hashes"].items():
        path=Path(name)
        assert path.is_relative_to(STUDY.parents[1]) and ".." not in path.parts and sha(path.read_bytes())==expected, f"changed geometry source {name}"
    packed=json.loads((AREA/"first-joint-77184.json").read_bytes());rows=packed["native_rows"];order=packed["nonnative_order"]
    assert len(rows)==64 and [r["native_id"] for r in rows]==request["native_ids"]
    assert sum(r["counts"]["retained"] for r in rows)==52676 and len(order)==1206
    command=["node",str(AREA/"classify-joint-geometry.mjs"),str(STUDY),str(work/"base/forbidden.bin"),str(work/"primary/forbidden.bin"),str(work/"base/templates.txt")]
    out=work/"classified.json"
    for i,r in enumerate(rows):
        if i%4!=lane:continue
        idx=r["native_id"];path=WORK/"rows"/f"n{idx:04d}.json"
        old=file_at(tip(),path)
        if old is not None:
            q=validate(old,r,order)
            if idx==4662:
                assert sha(old)==request["first_physical_sha256"]
                subprocess.run(command+[str(idx),str(out)],check=True,timeout=1200)
                assert json.loads(out.read_bytes())==q,"independent hosted reference replay disagrees"
            continue
        subprocess.run(command+[str(idx),str(out)],check=True,timeout=1200)
        payload=out.read_bytes();q=validate(payload,r,order);append(path,payload,idx,len(q["remaining"]))
        print(json.dumps({"native_id":idx,"input":q["accepted_joint_input"],"remaining":len(q["remaining"]),"sha256":sha(payload)}),flush=True)

if __name__=="__main__":main()
