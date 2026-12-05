"""Create and inspect a one-file Git branch directly on the fresh canonical main."""
import hashlib
import json
import lzma
import os
from pathlib import Path
import subprocess

cwd=Path.cwd()
root=cwd/"canonical"
evidence=cwd/"evidence"/os.environ["PACKET"]/"resume-g2"/"world-board"
source=evidence/"witness-tape-repair"/"Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean"
candidate=evidence/"clean-verified"
request=json.loads((candidate/"official-request.json").read_bytes())
base=request["upstream_base"]
env={**os.environ,"GIT_INDEX_FILE":str(Path(os.environ["RUNNER_TEMP"])/"only-h1.index"),"GIT_AUTHOR_NAME":"Math fleet","GIT_COMMITTER_NAME":"Math fleet","GIT_AUTHOR_EMAIL":"math-fleet@users.noreply.github.com","GIT_COMMITTER_EMAIL":"math-fleet@users.noreply.github.com"}
def git(*args,input_data=None):
    return subprocess.check_output(["git","-C",str(root),*args],input=input_data,env=env)
def line(*args,input_data=None):
    return git(*args,input_data=input_data).decode().strip()
assert line("rev-parse","HEAD")==base
path=request["submission"]
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()==request["submission_sha256"]
assert line("ls-tree",base,"--",path)==""
git("read-tree",base)
blob=line("hash-object","-w","--stdin",input_data=raw)
assert blob=="38a088050cf584ba139ad5052b0a79d77672273e"
git("update-index","--add","--cacheinfo","100644,"+blob+","+path)
tree=line("write-tree")
child=line("commit-tree",tree,"-p",base,input_data=b"Prove the finite Erdos107 H1 coloring step with the original binary certificate\n")
ref="refs/heads/w40-verified-finite-h1"
git("update-ref",ref,child)
assert line("rev-parse",child+"^")==base
assert line("diff-tree","-r","--no-commit-id","--name-status",base,child)=="A\t"+path
from_branch=git("show",child+":"+path)
assert from_branch==raw
packed=lzma.compress(from_branch,preset=9)
assert hashlib.sha256(packed).hexdigest()==request["submission_xz_sha256"]
(candidate/request["submission_xz"]).write_bytes(packed)
results=cwd/"clean-branch"
results.mkdir(exist_ok=True)
bundle=results/"finite-h1.bundle"
git("bundle","create",str(bundle),ref,"^"+base)
git("bundle","verify",str(bundle))
record={"branch":ref,"commit":child,"parent":base,"tree":tree,"diff":[["A",path]],"source_blob":blob,"source_sha256":request["submission_sha256"],"input_xz_sha256":request["submission_xz_sha256"],"bundle_sha256":hashlib.sha256(bundle.read_bytes()).hexdigest(),"bundle_prerequisite":base,"publication":"Local clean branch retained as a bundle while pre-existing upstream PR 183529 is open."}
(results/"verified-branch.json").write_text(json.dumps(record,indent=2)+"\n")
print("W40_CLEAN_BRANCH="+json.dumps(record,separators=(",",":")))
