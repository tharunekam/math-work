"""Persist one mathematically disjoint lane of the nonnative host census."""
import base64
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
import zlib

BRANCH = "research/math-fleet/w102"
AREA = Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/global-vector-hosts/signed-638103")
MASK = "f3d06b8e9b0feb33468629be4acaa229e9ebd616312073c11a5a08f7dd966d42"
CLASSES = "af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc"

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

def validate(raw,lo,hi,rules,solver):
    q=json.loads(raw)
    assert q["frozen_signed_mask"]==MASK and q["rule_sha256"]==rules and q["solver_sha256"]==solver
    assert q["incidence_labels_sha256"]==CLASSES
    s=q["stats"]
    assert (s["begin"],s["end"],s["visited"])==(lo,hi,hi-lo)
    assert 0<=s["supports"]<=s["disjoint"]<=s["visited"] and s["templates"]>=s["supports"]
    data=zlib.decompress(base64.b64decode(q["possible_zlib_base64"],validate=True))
    assert len(data)==597872 and sha(data)==q["possible_sha256"] and sum(v.bit_count() for v in data)==s["possible_cells"]

def append(path,raw,lo,hi):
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
                git("-c","user.name=W102 host census","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-qm",f"mo-460505 W102 screen nonnative signed vector-host range [{lo},{hi})",cwd=repo)
                pushed=git("push","origin","HEAD:refs/heads/"+BRANCH,cwd=repo,check=False)
                if not pushed.returncode: return
                if not any(key in pushed.stderr for key in (b"fetch first",b"non-fast-forward",b"cannot lock ref",b"failed to update ref",b"expected")):
                    raise RuntimeError(pushed.stderr.decode())
            finally:
                git("worktree","remove","--force",str(repo))
        time.sleep(min(attempt+1,9)+random.random())
    raise RuntimeError("could not commit a verified range after 21 leases")

def main():
    assert os.environ["GITHUB_REPOSITORY"]=="tharunekam/math-work" and os.environ["GITHUB_REF"]=="refs/heads/"+BRANCH
    lane=int(sys.argv[1])
    work=Path(sys.argv[2]).resolve()
    assert 0<=lane<4
    binary=work/"solver"
    groups=work/"augmented.groups"
    data=work/"data"
    hash_rules=sha((data/"signed-rules.txt").read_bytes())
    hash_cpp=sha((AREA.parent/"host-sweep.cpp").read_bytes())
    assert sha((data/"forbidden.bin").read_bytes())==MASK and sha(groups.read_bytes())==CLASSES
    request=json.loads((AREA/"requests"/"first-638103.json").read_text())
    assert hash_cpp==request["cpp_sha256"] and hash_rules==request["rule_sha256"]
    assert sha((AREA/"export.mjs").read_bytes())==request["export_sha256"]
    for idx,lo in enumerate(range(0,925771,25000)):
        if idx%4!=lane: continue
        hi=min(lo+25000,925771)
        path=AREA/"ranges"/f"r{lo:06}-{hi:06}.json"
        existing=file_at(tip(),path)
        if existing is not None:
            validate(existing,lo,hi,hash_rules,hash_cpp);continue
        dst=work/"range"
        subprocess.run([str(binary),str(data),str(lo),str(hi),str(dst),str(groups),str(data/"signed-rules.txt")],check=True,timeout=1200)
        bits=dst.with_suffix(".bin").read_bytes()
        stats=json.loads(dst.with_suffix(".json").read_text())
        q={"specimen":323,"scope":"nonnative vector hosts of first 638103 signed universe","frozen_signed_mask":MASK,
           "incidence_labels_sha256":CLASSES,"rule_sha256":hash_rules,"solver_sha256":hash_cpp,"stats":stats,
           "possible_sha256":sha(bits),"possible_zlib_base64":base64.b64encode(zlib.compress(bits,9)).decode()}
        raw=(json.dumps(q,separators=(",",":"))+"\n").encode()
        validate(raw,lo,hi,hash_rules,hash_cpp)
        append(path,raw,lo,hi)
        print(json.dumps(stats),flush=True)

if __name__=="__main__": main()
