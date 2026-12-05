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
expected_child="cec897049ae35215cc7c43bf9c66903bad1a0bf5"
assert tree=="9dd764409e3b70ad86e3a7df9b6e36601a89e65b"
from datetime import datetime, timezone
start=int(datetime(2026,12,5,4,56,tzinfo=timezone.utc).timestamp())
message=b"Prove the finite Erdos107 H1 coloring step with the original binary certificate\n"
for timestamp in range(start,start+121):
    ident="Math fleet <math-fleet@users.noreply.github.com> "+str(timestamp)+" +0000"
    raw_commit=("tree "+tree+"\nparent "+base+"\nauthor "+ident+"\ncommitter "+ident+"\n\n").encode()+message
    computed=hashlib.sha1(b"commit "+str(len(raw_commit)).encode()+b"\x00"+raw_commit).hexdigest()
    if computed==expected_child:
        break
else:
    raise ValueError("Original clean Git commit identity did not match")
child=line("hash-object","-t","commit","-w","--stdin",input_data=raw_commit)
assert child==expected_child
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
assert hashlib.sha256(bundle.read_bytes()).hexdigest()=="eb3e12c6300942314e98fae67275a120adbd91fd3d3d5ce572378edfcbf15227"
record={"branch":ref,"commit":child,"parent":base,"tree":tree,"diff":[["A",path]],"source_blob":blob,"source_sha256":request["submission_sha256"],"input_xz_sha256":request["submission_xz_sha256"],"bundle_sha256":hashlib.sha256(bundle.read_bytes()).hexdigest(),"bundle_prerequisite":base,"publication":"Local clean branch retained as a bundle while pre-existing upstream PR 183529 is open."}
(results/"verified-branch.json").write_text(json.dumps(record,indent=2)+"\n")
print("W40_CLEAN_BRANCH="+json.dumps(record,separators=(",",":")))

import base64
for prefix,data in [("W40_CLEAN_GIT",bundle.read_bytes()),("W40_CLEAN_GIT_META",(results/"verified-branch.json").read_bytes())]:
    for offset in range(0,len(data),7500):
        print(prefix+"_%03d="%(offset//7500)+base64.b64encode(data[offset:offset+7500]).decode())
    print(prefix+"_SHA256="+hashlib.sha256(data).hexdigest())
