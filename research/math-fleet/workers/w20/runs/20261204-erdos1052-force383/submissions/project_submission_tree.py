"""Compute the exact root tree of a single proof addition from a pinned Git snapshot."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import re


def oid(kind,data):
    return hashlib.sha1(kind.encode()+b" "+str(len(data)).encode()+b"\0"+data).hexdigest()


def tree(entries):
    if len({x[1] for x in entries})!=len(entries):
        raise ValueError("Duplicate tree entry")
    chunks=[]
    for mode,name,sha in sorted(entries,key=lambda x:x[1].encode()+(
            b"/" if x[0].lstrip("0")=="40000" else b"")):
        if "/" in name or "\0" in name or not re.fullmatch(r"[0-9a-f]{40}",sha):
            raise ValueError("Invalid Git tree entry")
        chunks.extend([mode.lstrip("0").encode(),b" ",name.encode(),b"\0",bytes.fromhex(sha)])
    return oid("tree",b"".join(chunks))


def project(snapshot,source,path,expected_sha256):
    if not re.fullmatch(r"proofs/[A-Za-z0-9_.\x27-]+\.lean",path):
        raise ValueError("Invalid proof path")
    if hashlib.sha256(source).hexdigest()!=expected_sha256:
        raise ValueError("Proof does not match the specified verified digest")
    commit=snapshot["base_commit_text"].encode()
    if oid("commit",commit)!=snapshot["base_commit"] or commit.splitlines()[0]!=(
            "tree "+snapshot["root_tree"]).encode():
        raise ValueError("The upstream parent commit and root tree do not match")
    if tree(snapshot["root"])!=snapshot["root_tree"]:
        raise ValueError("Pinned root tree failed its Git hash check")
    child=next(x for x in snapshot["root"] if x[1]=="proofs")
    if child[0]!="040000" or tree(snapshot["proofs"])!=child[2]:
        raise ValueError("Pinned proofs subtree failed its Git hash check")
    name=path.split("/")[1]
    if any(entry[1]==name for entry in snapshot["proofs"]):
        raise ValueError("Proof already exists at the pinned main commit")
    blob=oid("blob",source)
    proofs_tree=tree([*snapshot["proofs"],["100644",name,blob]])
    root_tree=tree([[mode,n,proofs_tree if n=="proofs" else s] for mode,n,s in snapshot["root"]])
    return dict(parent=snapshot["base_commit"],parent_tree=snapshot["root_tree"],
        initial_proofs_tree=child[2],new_proofs_tree=proofs_tree,expected_tree=root_tree,
        path=path,mode="100644",proof_bytes=len(source),sha256=expected_sha256,git_blob=blob)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--snapshot",type=Path,required=True)
    ap.add_argument("--proof",type=Path,required=True)
    ap.add_argument("--path",required=True)
    ap.add_argument("--sha256",required=True)
    ap.add_argument("--commit-json",type=Path,help="Previously fetched GitHub Git commit response")
    a=ap.parse_args()
    report=project(json.loads(gzip.decompress(a.snapshot.read_bytes())),a.proof.read_bytes(),a.path,a.sha256)
    if a.commit_json:
        commit=json.loads(a.commit_json.read_text())
        if [p["sha"] for p in commit["parents"]]!=[report["parent"]] or commit["tree"]["sha"]!=report["expected_tree"]:
            raise ValueError("Fetched commit is not a single-file addition on the exact upstream parent")
        report["observed_commit"]=commit["sha"]
    print(json.dumps(report,sort_keys=True))
