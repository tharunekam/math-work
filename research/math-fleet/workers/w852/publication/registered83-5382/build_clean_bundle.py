"""Build a portable, self-authenticating Git bundle with only the three proof additions."""
from pathlib import Path
import base64, hashlib, json, os, subprocess, zlib

target=Path("parent").resolve()
out=Path("clean-bundle").resolve()
out.mkdir()
from_dir=Path("evidence/research/math-fleet/workers/w852/publication/registered83-5382").resolve()
base="b26a3f9b043269d5b9eebc1d391ddf11d50233d5"
branch="batch/w852-erdos1052-three-divisor83-leaves"
rows=json.loads((from_dir/"sources.json").read_bytes())["proofs"]
env={**os.environ,"GIT_AUTHOR_NAME":"tharunekam","GIT_AUTHOR_EMAIL":"tharunekam@users.noreply.github.com","GIT_COMMITTER_NAME":"tharunekam","GIT_COMMITTER_EMAIL":"tharunekam@users.noreply.github.com","GIT_AUTHOR_DATE":"2026-12-08T10:35:00+0000","GIT_COMMITTER_DATE":"2026-12-08T10:35:00+0000"}
def git(*args,data=None):
    return subprocess.check_output(["git","-C",str(target),*args],input=data,env=env)
def strgit(*args):
    return git(*args).decode().strip()
assert strgit("rev-parse","HEAD")==base
branch_before=strgit("ls-remote","https://github.com/tharunekam/open-math-agents.git","refs/heads/"+branch)
for row in rows:
    f=from_dir/row["target"]
    source=f.read_bytes()
    assert hashlib.sha256(source).hexdigest()==row["sha256"]
    assert strgit("rev-parse",base+":"+row["parent"])==row["parent_git_blob"]
    assert not git("ls-tree",base,"--",row["target"])
    blob=git("hash-object","-w","--stdin",data=source).decode().strip()
    git("update-index","--add","--cacheinfo","100644,"+blob+","+row["target"])
tree=strgit("write-tree")
commit=git("commit-tree",tree,"-p",base,data=b"Prove three registered Erd\xc5\x91s 1052 divisor-83 terminal cases\n").decode().strip()
git("update-ref","refs/heads/"+branch,commit)
assert set(strgit("diff-tree","--no-commit-id","--name-status","-r",base,commit).splitlines())=={"A\t"+row["target"] for row in rows}
for row in rows: assert git("show",commit+":"+row["target"])==(from_dir/row["target"]).read_bytes()
git("bundle","create",str(out/"three-proofs.bundle"),"refs/heads/"+branch,"^"+base)
git("bundle","verify",str(out/"three-proofs.bundle"))
patch=git("diff","--binary","--full-index",base,commit)
(out/"three-proofs.patch").write_bytes(patch)
raw=git("cat-file","commit",commit)
(out/"commit.raw").write_bytes(raw)
(out/"commit-tree.txt").write_bytes(git("ls-tree",tree))
meta={"base":base,"commit":commit,"tree":tree,"proofs_tree":strgit("rev-parse",commit+":proofs"),"branch":branch,"branch_before":branch_before,"files":{r["target"]:strgit("rev-parse",commit+":"+r["target"]) for r in rows},"bundle_sha256":hashlib.sha256((out/"three-proofs.bundle").read_bytes()).hexdigest(),"bundle_bytes":(out/"three-proofs.bundle").stat().st_size,"patch_sha256":hashlib.sha256(patch).hexdigest(),"patch_bytes":len(patch),"commit_bytes_b64":base64.b64encode(raw).decode(),"source":os.environ["GITHUB_SHA"]}
(out/"handoff.json").write_text(json.dumps(meta,indent=2)+"\n")
print("CLEAN_GIT_HANDOFF "+json.dumps(meta,sort_keys=True))
if meta["bundle_bytes"]<=50000:
    print("CLEAN_GIT_BUNDLE "+base64.b64encode((out/"three-proofs.bundle").read_bytes()).decode())
