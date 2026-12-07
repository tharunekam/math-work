#!/usr/bin/env python3
"""Store one reproducible proof packet on the W102 branch using fast-forward writes."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

BRANCH = "research/math-fleet/w102"
PREFIX = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/third-physical/row-"
ALLOWED = {1731,1733,1289,1290,1291,1292,4613,4614,4657,4659,1365,1366,1367,1368,4693,4694}
def git(*args, check=True, data=None, env=None):
    return subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=check, env=env)
def fetch():
    git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", "refs/heads/"+BRANCH)
    return git("rev-parse", "FETCH_HEAD").stdout.decode().strip()
def work(mode,path,filename):
    suffix=path.removeprefix(PREFIX)
    match=re.fullmatch(r"(\d+)/(range-\d{3}|complete)\.json",suffix)
    if not path.startswith(PREFIX) or match is None or int(match[1]) not in ALLOWED:
        raise ValueError("outside immutable native-1352 scope")
    for attempt in range(12):
        head=fetch()
        old=git("cat-file","-e",head+":"+path,check=False)
        if old.returncode==0:
            raw=git("show",head+":"+path).stdout
            if mode=="get":
                Path(filename).write_bytes(raw)
            elif raw!=Path(filename).read_bytes():
                raise ValueError("refusing to overwrite a different mathematical checkpoint")
            print(head)
            return
        if mode=="get":
            print("ABSENT")
            return
        if mode!="put": raise ValueError("unknown mode")
        data=Path(filename).read_bytes()
        blob=git("hash-object","-w","--stdin",data=data).stdout.decode().strip()
        with tempfile.TemporaryDirectory() as wd:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(wd)/"index"))
            git("read-tree",head,env=env)
            git("update-index","--add","--cacheinfo","100644,"+blob+","+path,env=env)
            tree=git("write-tree",env=env).stdout.decode().strip()
        digest=hashlib.sha256(data).hexdigest()
        message="mo-460505 w102: verify compulsory native-1352 host "+suffix+" ["+digest[:12]+"]"
        proposed=git("commit-tree",tree,"-p",head,"-m",message).stdout.decode().strip()
        push=git("push","--porcelain","origin",proposed+":refs/heads/"+BRANCH,check=False)
        if push.returncode==0:
            if git("rev-parse",proposed+":"+path).stdout.decode().strip()!=blob: raise RuntimeError("blob mismatch")
            print(proposed)
            return
        if b"non-fast-forward" not in push.stderr+push.stdout and b"fetch first" not in push.stderr+push.stdout and b"cannot lock ref" not in push.stderr+push.stdout:
            raise RuntimeError(push.stderr.decode(errors="replace"))
        time.sleep(min(7,0.4*2**attempt))
    raise RuntimeError("branch moved on every attempt; already published proofs are intact")
if __name__=="__main__":
    work(*sys.argv[1:])
