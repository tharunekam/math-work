"""Restore the immutable closure of the original compiled 44-point bound and audit its Finset transfer."""
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import zipfile

HERE=Path(__file__).resolve().parent
BUILD=Path(sys.argv[2]).resolve()
PRIOR=Path(sys.argv[3]).resolve()
PIN="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED={"Classical.choice","propext","Quot.sound"}

def restore():
    BUILD.mkdir(parents=True,exist_ok=True)
    plan=json.loads((HERE/"canonical44-inputs.json").read_bytes())
    sources={}
    conflicts=set()
    def keep(name,data):
        leaf=PurePosixPath(name).name
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.(?:lean|olean)",leaf):
            return
        path=BUILD/leaf
        if leaf.endswith(".lean"):
            identity=hashlib.sha256(data).hexdigest()
            if leaf in sources and sources[leaf]!=identity:
                conflicts.add(leaf)
            sources[leaf]=identity
        if not path.exists():
            path.write_bytes(data)
    for run,items in plan.items():
        for identifier,name,size,digest in items:
            archive=BUILD/"provider.zip"
            with archive.open("wb") as dest:
                subprocess.run(["gh","api",f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{identifier}/zip"],stdout=dest,check=True)
            assert archive.stat().st_size==size and "sha256:"+hashlib.sha256(archive.read_bytes()).hexdigest()==digest
            with zipfile.ZipFile(archive) as zipin:
                for file in zipin.infolist():
                    if file.filename.endswith(".tar.gz"):
                        with zipin.open(file) as stream,tarfile.open(fileobj=stream,mode="r|gz") as payload:
                            for mem in payload:
                                if mem.isfile() and mem.name.endswith((".lean",".olean")):
                                    keep(mem.name,payload.extractfile(mem).read())
                    elif file.filename.endswith((".lean",".olean")):
                        keep(file.filename,zipin.read(file))
            archive.unlink()
            print(f"Checked original artifact {identifier} ({name})",flush=True)
    expected=(HERE/"Combined44.lean").read_bytes()
    assert (BUILD/"Combined44.lean").read_bytes()==expected and (BUILD/"Combined44.olean").is_file()
    visited=set()
    def inspect(module):
        if module=="Std" or module in visited:
            return
        source=BUILD/(module+".lean")
        assert source.name not in conflicts and (BUILD/(module+".olean")).is_file(),module
        code=source.read_text(encoding="utf-8")
        assert not re.search(r"\b(?:sorry|admit|native_decide|sorryAx|implemented_by)\b|^\s*axiom\s",code,re.M),module
        visited.add(module)
        for dep in re.findall(r"^import (\w+)\s*$",code,re.M):
            inspect(dep)
    inspect("Combined44")
    (BUILD/"canonical44-closure.json").write_text(json.dumps({n:sources[n+".lean"] for n in sorted(visited)},indent=2)+"\n")
    print("Verified original import closure",len(visited),flush=True)

def canonical():
    inputs={"IntervalBridge":(HERE.parent/"extrema/CanonicalBridge.lean",None),
        "CountTransfer":(PRIOR/"CountTransfer.lean","2fdd2d3e8bded76cdfc78b65367f4ca7e68cbfb9"),
        "SharpWitness90":(PRIOR/"SharpWitness90.lean","f110a93cb3f9a6164939c5f79bfbc6b514493079"),
        "SharpWitness90Finset":(PRIOR/"SharpWitness90Finset.lean","53e1323c3460c173e070284743c98ca2443a26dd"),
        "Bounds90Finset44":(HERE/"Bounds90Finset44.lean",None)}
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join([str(BUILD)]+[str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p])
    commands=[]
    def run(label,*cmd):
        args=["lean",*cmd]
        commands.append(args)
        result=subprocess.run(args,cwd=BUILD,env=env,text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (BUILD/(label+".log")).write_text(result.stdout,encoding="utf-8")
        print(label,result.returncode,result.stdout[-4000:],flush=True)
        result.check_returncode()
        return result.stdout
    version=run("stock","--version").strip()
    assert PIN in version and "4.33.1" in version
    run("original-44","-DwarningAsError=true","-j1","-o","Combined44.olean","Combined44.lean")
    for name,(path,identity) in inputs.items():
        data=path.read_bytes()
        if identity:
            assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==identity
        (BUILD/(name+".lean")).write_bytes(data)
        run(name,"-DwarningAsError=true","-j1","-o",name+".olean",name+".lean")
    names=["Erdos142Interval90.CertifiedContiguous.exact_density","Erdos142Interval90.CertifiedContiguous.upper44",
        "FourAP90.intervalBound_of_count","FourAP90.sharp_example","Erdos142Interval90.finset_le44","Erdos142Interval90.bounds90_le44"]
    (BUILD/"AuditCanonical44.lean").write_text("import Bounds90Finset44\n"+"".join("#print axioms "+n+"\n" for n in names))
    raw=run("axioms44","--json","AuditCanonical44.lean")
    audit={}
    for line in raw.splitlines():
        m=json.loads(line)
        assert m["severity"]=="information"
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",m["data"].strip())
        assert match and match[1] not in audit
        audit[match[1]]=sorted(v.strip() for v in (match[2] or "").split(",") if v.strip())
        assert set(audit[match[1]])<=ALLOWED
    assert set(audit)==set(names)
    record={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
        "formal_conjectures":os.environ["FC"],"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474",
        "original_combined_job":145924370785,"commands":commands,"axioms":audit,"lower":40,"upper":44,"exit_status":0}
    (BUILD/"canonical44.receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record),flush=True)
if sys.argv[1]=="restore":
    restore()
else:
    assert sys.argv[1]=="canonical"
    canonical()
