"""Prepare one detached, byte-verified remote commit. The script performs no Lean runs."""
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

out=Path(__file__).resolve().parent
old=out.parent
ck=out/"checkout"
head,=sys.argv[1:]
assert re.fullmatch(r"[0-9a-f]{40}",head)
pins=json.loads((out/"basis-reconciliation.json").read_bytes())
cand=json.loads((old/"candidate.json").read_bytes())
old_manifest=json.loads((old/"inputs.json").read_bytes())
remote=json.loads((out/"remote-read.json").read_bytes())
assert remote["repo"]=="tharunekam/open-math-agents" and remote["want"]==head
base=pins["base"]; tree=pins["expected_candidate_root"]
env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0",GIT_OPTIONAL_LOCKS="0",GIT_ALLOW_PROTOCOL="file")
tag="fork-head-attempt1"

def run(args,**kw):
    return subprocess.run(args,env=env,check=True,stdout=subprocess.PIPE,**kw).stdout

def git(*args):
    return run(["git","-C",str(ck),*args])

def sha(b):
    return hashlib.sha256(b).hexdigest()

def save(name,data):
    (out/name).write_text(json.dumps(data,indent=2)+"\n")

scripts={
    "prepare_manifest.py":"4bb0149a54bb26e917da6559d6b0861852363712308128ab893c9713eaf9b6d6",
    "run_bound.py":"2d7a9610a9ef01b08c516c0d78579e42af05089eea7789bafa9a0a2f08630084",
    "launch.sh":"2f3955a1ab803fe92f126ad025a4cecf4ec0b8d1dad4e223d29fb699c101f326",
    "review_terminal.py":"b93dee3529ed3f0568073c57e83bb2d202cc6fe22521d9f68075a0f30a2bfb7a"
}
def adapt(name, changes):
    original=(old/name).read_bytes()
    assert sha(original)==scripts[name]
    before=original.decode()
    after=before
    for a,b in changes:
        assert after.count(a)==1, a
        after=after.replace(a,b)
    (out/name).write_text(after)
    (out/name).chmod((old/name).stat().st_mode&0o777)
    patch=difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile="old/"+name,tofile="fork-candidate/"+name)
    (out/(name+".diff")).write_text("".join(patch))

basis=out/"basis.git"
raw=run(["git","--git-dir="+str(basis),"cat-file","commit",head])
assert hashlib.sha1(b"commit "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==head
headers=raw.split(b"\n\n",1)[0].splitlines()
assert [l[7:].decode() for l in headers if l.startswith(b"parent ")]==[base]
assert [l[5:].decode() for l in headers if l.startswith(b"tree ")]==[tree]
(out/"commit.raw").write_bytes(raw)
if not ck.exists():
    run(["git","init","--quiet",str(ck)])
    (ck/".git/objects/info/alternates").write_text(str(basis/"objects")+"\n")
    git("config","index.version","4")
    git("config","core.sparseCheckout","true")
    git("config","core.sparseCheckoutCone","false")
    (ck/".git/info/sparse-checkout").write_bytes((old/"checkout/.git/info/sparse-checkout").read_bytes())
    with (out/"detached-checkout.stderr").open("wb") as errs:
        git_result=subprocess.run(["git","-C",str(ck),"checkout","--detach","--quiet",head],env=env,capture_output=True)
        errs.write(git_result.stderr)
        git_result.check_returncode()
    (ck/"statements").mkdir(exist_ok=True)
assert git("rev-parse","HEAD").decode().strip()==head
assert git("rev-parse","HEAD:proofs").decode().strip()==pins["expected_proofs_tree"]
assert git("diff-tree","--no-commit-id","--raw","--no-abbrev","-r",base,head).decode().strip()==pins["sole_diff"]
save("candidate.json",{**cand,"head":head,"tree":tree,"parent":base,"parent_tree":pins["base_tree"],"remote":"tharunekam/open-math-agents","raw_commit_sha256":sha(raw),"git_author_header":next(l.decode() for l in headers if l.startswith(b"author ")),"git_committer_header":next(l.decode() for l in headers if l.startswith(b"committer "))})
adapt("prepare_manifest.py",[(cand["head"],head),(cand["parent"],base),(cand["tree"],tree),('RT = ROOT.parent / "lean-runtime"','RT = ROOT.parent.parent / "lean-runtime"')])
run([sys.executable,"-B",str(out/"prepare_manifest.py")])
fresh=json.loads((out/"inputs.json").read_bytes())
assert fresh["files"]==old_manifest["files"]
manifest_sha=sha((out/"inputs.json").read_bytes())
adapt("run_bound.py",[(sha((old/"inputs.json").read_bytes()),manifest_sha)])
adapt("launch.sh",[(cand["head"],head),("attempt1-original",tag),('cd "$evidence/.."','cd "$evidence/../.."')])
adapt("review_terminal.py",[("attempt1-original",tag)])
pre=json.loads(run(["bash",str(out/"launch.sh"),"preflight"]))
assert pre["head"]==head and pre["input_count"]==109 and pre["stock_checker_launched"] is False
save("execution-preflight.json",pre)
archive=["base-commit.raw","basis-reconciliation.json","basis-inputs.json","remote-read.json","commit.raw","candidate.json","preflight.json","runtime.json","stock-lint.json","inputs.json","execution-preflight.json"]
archive+=list(scripts)+[n+".diff" for n in scripts]
save("preparation-receipt.json",{"status":"actual remote fork head bound; stock checker not launched","source_pr":108944,"source_author":"parker-spec","actual_head":head,"actual_base":base,"actual_root":tree,"proofs_tree":pins["expected_proofs_tree"],"proof_blob":cand["proof_blob"],"proof_sha256":cand["proof_sha256"],"checked_file_count":109,"preflight":pre,"files":{n:sha((out/n).read_bytes()) for n in archive}})
print(pre)
