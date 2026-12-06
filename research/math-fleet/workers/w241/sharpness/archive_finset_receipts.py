"""Archive the exact two official Finset receipts after reviewing every source digest."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w241"
ROOT = "research/math-fleet/workers/w241"
PREFIX = ROOT + "/receipts/endpoint-span/"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BASICS = ["BoundedRules", "OrderedRun", "ConvexUnion", "SeparatedInteriors", "ConvexWitness", "ParityWitness"]
PARITY = ["even_set_of_witness", "even_six_of_joined"]
CASES = [
    ("arm64-parity", 15943447879, 47539362401, 145733930294, "617004615fce533c2119bf260f19c225944e48c7",
     "db1986c90ccc6211513984a58f7758ad8d31d4b3bdab27b6cdafa6f01195e3b3", BASICS, PARITY),
    ("finite-lower", 15944105395, 47545952958, 145754484317, "90add58d52de81f1d3d8a396714b5c0228b492cf",
     "1c909758414fec6701a4a4c410260d71ea7723e231ba23d34d54f382cfb98790",
     BASICS + ["EndpointWitness", "HexagonLower", "FiniteLower"], PARITY + ["list_of_even_set","fiveThree_finset_lower","fourFour_finset_lower"]),
]

def gh(route):
    return subprocess.check_output(["gh","api","repos/"+REPO+"/"+route],timeout=90)
def git(*args,input=None,extra=None):
    return subprocess.check_output(["git",*args],input=input,env={**os.environ,**(extra or {})},timeout=180)
def sha(data):return hashlib.sha256(data).hexdigest()
def collect():
    result={}
    for label,aid,rid,jid,head,digest,units,theorems in CASES:
        meta=json.loads(gh("actions/artifacts/"+str(aid)))
        job=json.loads(gh("actions/jobs/"+str(jid)))
        assert meta["digest"]=="sha256:"+digest and not meta["expired"]
        assert meta["workflow_run"]["head_sha"]==head and meta["workflow_run"]["id"]==rid
        assert job["run_id"]==rid and job["conclusion"]=="success" and job["status"]=="completed"
        raw=gh("actions/artifacts/"+str(aid)+"/zip")
        assert len(raw)==meta["size_in_bytes"] and sha(raw)==digest
        git("fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin",head)
        with ZipFile(io.BytesIO(raw)) as archive:
            read=lambda name:archive.read(name).decode()
            assert read("revisions.txt").splitlines()==[head,MATHLIB]
            assert read("exit").strip()=="0" and LEAN in read("version.txt")
            log=read("lean.log")
            assert "sorryAx" not in log and "declaration uses 'sorry'" not in log and "error:" not in log
            source={name:h for h,name in (line.split() for line in read("source.sha256").splitlines())}
            compiled={name:h for h,name in (line.split() for line in read("compiled.sha256").splitlines())}
            assert set(source)=={v+".lean" for v in units}
            assert set(compiled)=={v+".olean" for v in units} and all(re.fullmatch(r"[0-9a-f]{64}",v) for v in compiled.values())
            commands=read("commands.txt").splitlines()
            assert len(commands)==len(units)
            for cmd,unit in zip(commands,units):
                assert cmd.endswith("/lean -o "+unit+".olean "+unit+".lean")
                proof=git("show",head+":"+ROOT+"/sharpness/"+unit+".lean")
                assert sha(proof)==source[unit+".lean"]
            expected={"propext","Classical.choice","Quot.sound"}
            audited={}
            for theorem in theorems:
                name="W241Bounds.OrderedRun."+theorem
                hits=[line for line in log.splitlines() if line.startswith("'"+name+"' depends on axioms: [")]
                assert len(hits)==1 and hits[0].endswith("]")
                axioms=hits[0].split("[",1)[1][:-1].split(", ")
                assert set(axioms)<=expected
                audited[name]=axioms
            account={"artifact":aid,"run":rid,"job":jid,"source":head,"outer_sha256":digest,"original_bytes":len(raw),
                 "compiler":read("version.txt").strip(),"mathlib":MATHLIB,"commands":commands,"sources":source,
                 "compiled":compiled,"exit":0,"axioms":audited}
        result[PREFIX+label+"-official.zip"]=raw
        result[PREFIX+label+"-official.json"]=(json.dumps(account,indent=2)+"\n").encode()
        print("Validated original",label,aid,digest,len(units),"sources",len(theorems),"axiom reports",flush=True)
    return result

def publish(files, *, prefix=PREFIX, message="Erdos107 H2: preserve both byte-verified official Finset receipts and their source-bound audits; 0 sorry"):
    if prefix not in (PREFIX, ROOT + "/next-census/evidence/", ROOT + "/verification/"):raise ValueError("disallowed worker archive directory")
    if os.environ.get("GITHUB_REPOSITORY")!=REPO or os.environ.get("GITHUB_REF_NAME")!=BRANCH:raise ValueError("unexpected branch")
    blobs={path:git("hash-object","-w","--stdin",input=data).decode().strip() for path,data in files.items()}
    for attempt in range(3):
        git("fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin","refs/heads/"+BRANCH)
        base=git("rev-parse","FETCH_HEAD").decode().strip()
        patch={}
        for path,blob in blobs.items():
            old=git("ls-tree",base,"--",path).decode().split()
            if old and old[2]!=blob:raise ValueError("refusing to replace a different original receipt")
            if not old:patch[path]=blob
        if not patch:
            print("Identical originals already present on",base);return
        with tempfile.TemporaryDirectory() as tmp:
            idx={"GIT_INDEX_FILE":str(Path(tmp)/"index")}
            git("read-tree",base,extra=idx)
            for path,blob in patch.items():git("update-index","--add","--cacheinfo","100644,"+blob+","+path,extra=idx)
            tree=git("write-tree",extra=idx).decode().strip()
        commit=git("-c","user.name=github-actions[bot]","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com",
                   "commit-tree",tree,"-p",base,"-m",message).decode().strip()
        changed=set(git("diff-tree","--no-commit-id","--name-only","-r",base,commit).decode().splitlines())
        if changed!=set(patch) or not all(p.startswith(prefix) for p in changed):raise ValueError("receipt-only scope changed")
        outcome=subprocess.run(["git","push","origin",commit+":refs/heads/"+BRANCH],capture_output=True,timeout=120)
        if not outcome.returncode:
            print("Archived checked original bytes",base,commit,flush=True);return
        tip=git("ls-remote","origin","refs/heads/"+BRANCH).decode().split()[0]
        if tip==commit:return
        if tip==base:raise RuntimeError("normal receipt-branch push was rejected: "+outcome.stderr.decode()[:260])
    raise RuntimeError("concurrent W241 work changed the branch in every attempt")

if __name__=="__main__":publish(collect())
