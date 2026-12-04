"""Verify a one-file submission from local Git objects without network access."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


def check(repo,base,head,proof,path,sha256):
    if not all(re.fullmatch(r"[0-9a-f]{40}",x) for x in (base,head)):
        raise ValueError("Base and head must be immutable SHA-1 commit IDs")
    if not re.fullmatch(r"proofs/[A-Za-z0-9_.\x27-]+\.lean",path):
        raise ValueError("Invalid registered proof path")
    if not re.fullmatch(r"[0-9a-f]{64}",sha256):
        raise ValueError("The expected SHA-256 must be the verified source digest")
    env={**os.environ,"GIT_NO_REPLACE_OBJECTS":"1","GIT_NO_LAZY_FETCH":"1",
        "GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":os.devnull,
        "GIT_ALLOW_PROTOCOL":"","GIT_TERMINAL_PROMPT":"0"}
    def git(*args):
        return subprocess.check_output(["git","--no-pager","-C",str(repo),*args],
            env=env,stderr=subprocess.PIPE)
    def require(condition,message):
        if not condition:
            raise ValueError(message)
    def object_hash(kind,raw):
        return hashlib.sha1(kind+b" "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    for commit in (base,head):
        require(git("cat-file","-t",commit)==b"commit\n","Requested object is not a commit")
        require(object_hash(b"commit",git("cat-file","commit",commit))==commit,"Commit hash mismatch")
    header=git("cat-file","commit",head).split(b"\n\n",1)[0].splitlines()
    parents=[x[7:].decode() for x in header if x.startswith(b"parent ")]
    require(parents==[base],"The submission must have exactly the supplied base as parent")
    source=Path(proof).read_bytes()
    require(hashlib.sha256(source).hexdigest()==sha256,"Local proof differs from verified SHA-256")
    blob=object_hash(b"blob",source)
    delta=git("diff-tree","--no-commit-id","--no-abbrev","-r","--raw","-z",
        "--no-renames","--no-ext-diff","--ignore-submodules=none",base,head,"--")
    expected=(":000000 100644 "+"0"*40+" "+blob+" A").encode()+b"\0"+path.encode()+b"\0"
    require(delta==expected,"The full raw tree diff is not exactly one regular-file addition")
    require(git("cat-file","blob",blob)==source,"Submitted blob differs byte-for-byte")
    return dict(base=base,head=head,tree=git("rev-parse",head+"^{tree}").decode().strip(),
        path=path,bytes=len(source),sha256=sha256,git_blob=blob,mode="100644",
        changed_paths=1,parents=parents,external_access=False)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ("repo","base","head","proof","path","sha256"):
        ap.add_argument("--"+key,required=True)
    a=ap.parse_args()
    print(json.dumps(check(a.repo,a.base,a.head,a.proof,a.path,a.sha256),sort_keys=True))
