"""Compile one ordered shard or join its twelve authenticated output bundles."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("kind", choices=("finite","real"))
cli.add_argument("phase", choices=("shard","join"))
cli.add_argument("index", type=int, nargs="?")
a=cli.parse_args()
root=Path.cwd()
formal=root/"formal"
src=root/"source"
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
logdir=root/"reports"/a.kind
logdir.mkdir(parents=True,exist_ok=True)
work=root/("objects-"+a.kind)
work.mkdir(exist_ok=True)
def get(tag, archive, dst):
    folder=root/"downloads"/tag
    if not (folder/archive).is_file():
        folder.mkdir(parents=True,exist_ok=True)
        subprocess.run(["gh","run","download",os.environ["GITHUB_RUN_ID"],"--repo",os.environ["GITHUB_REPOSITORY"],
                        "--name",tag,"--dir",str(folder)],check=True)
    dst.mkdir(exist_ok=True)
    with tarfile.open(folder/archive) as tar:
        for entry in tar:
            if entry.isdir() and entry.name in (".","./"):
                continue
            name=entry.name.removeprefix("./")
            assert entry.isfile() and re.fullmatch(r"[A-Za-z0-9_.-]+",name),entry.name
            path=dst/name
            data=tar.extractfile(entry).read()
            if path.exists():
                assert path.read_bytes()==data,name
            else:
                path.write_bytes(data)

if not src.exists():
    get("gpath-source","source.tar.gz",src)
plan=json.loads((src/"plan.json").read_bytes())
env=os.environ.copy()
env["LEAN_PATH"]=str(formal)
if a.kind=="real":
    env.update(json.loads((root/"support/runtime.json").read_bytes())["vars"])
version=subprocess.check_output(["lean","--version"],text=True,env=env,cwd=formal).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
identity={"event":env["GITHUB_SHA"],"run":env["GITHUB_RUN_ID"],"compiler":version,"plan":sha(src/"plan.json"),"kind":a.kind}
prefix="GPath" if a.kind=="finite" else "GPReal"
base="GPathKernel" if a.kind=="finite" else "GPRealBase"
receipts={}
def compile_(name,make_object=True):
    source=src/(name+".lean") if make_object else formal/(name+".lean")
    if make_object:
        assert sha(source)==plan["sources"][name],name
        shutil.copyfile(source,formal/source.name)
    cmd=["lean","--trust=0","-j1","-s","131072"]
    if make_object:
        cmd+=["-o",name+".olean"]
    cmd.append(source.name)
    proc=subprocess.run(cmd,cwd=formal,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    report=proc.stdout.decode(errors="replace")
    log=logdir/(name+".log")
    log.write_bytes(proc.stdout)
    receipts[name]={"exit":proc.returncode,"source_sha256":sha(source),"output_sha256":sha(log)}
    (logdir/"checks.json").write_text(json.dumps(dict(identity,checks=receipts),sort_keys=True)+"\n")
    if proc.returncode or re.search(r"sorryAx|declaration uses .sorry.|error:",report):
        print(report[-20000:],flush=True)
        raise RuntimeError(name+" failed")
    if make_object:
        assert (formal/(name+".olean")).stat().st_size>0
        for ext in [".olean",".olean.private",".olean.server",".ir"]:
            obj=formal/(name+ext)
            if obj.is_file():
                shutil.copyfile(obj,work/obj.name)
    print(name, "passed",flush=True)
    return report

if a.phase=="shard":
    assert a.index is not None and 0<=a.index<12
    names=[base]+[prefix+node for node in plan["shards"][a.index]]
    for name in names:
        compile_(name)
    manifest=dict(identity,shard=a.index,checks=receipts,objects={p.name:sha(p) for p in sorted(work.iterdir())})
    (work/"manifest.json").write_text(json.dumps(manifest,sort_keys=True)+"\n")
    subprocess.run(["tar","-czf",a.kind+".tar.gz","-C",work,"."],check=True)
else:
    for i,nodes in enumerate(plan["shards"]):
        stage=root/(f"in-{a.kind}-{i}")
        get(f"gpath-{a.kind}-{i}",a.kind+".tar.gz",stage)
        manifest=json.loads((stage/"manifest.json").read_bytes())
        assert all(manifest[k]==v for k,v in identity.items()) and manifest["shard"]==i
        expected={base}|{prefix+n for n in nodes}
        assert set(manifest["checks"])==expected
        assert all(v["exit"]==0 and v["source_sha256"]==plan["sources"][k] for k,v in manifest["checks"].items())
        obj={p.name:sha(p) for p in stage.iterdir() if p.name!="manifest.json"}
        assert manifest["objects"]==obj
        assert {n[:-6] for n in obj if n.endswith(".olean")}==expected
        for name in obj:
            target=formal/name
            if target.exists():
                assert name.split(".",1)[0]==base and sha(target)==obj[name]
            else:
                shutil.copyfile(stage/name,target)
    for node in plan["final"]:
        compile_(prefix+node)
    module, theorem=("GPathRoot","GPathRootChecked") if a.kind=="finite" else ("GPHeavyPath","GPathReal.heavy_path_sparse_half")
    if a.kind=="real":
        compile_(module)
    (formal/"Fresh.lean").write_text(f"import {module}\n#check {theorem}\n#print axioms {theorem}\n")
    report=compile_("Fresh",False)
    match=re.search(re.escape("'"+theorem+"' depends on axioms:")+r"\s*\[([^\]]*)\]",report)
    if match:
        axioms={s.strip() for s in match.group(1).split(",")}
    else:
        assert "'"+theorem+"' does not depend on any axioms" in report
        axioms=set()
    assert axioms <= {"propext","Quot.sound","Classical.choice"}
    (logdir/"fresh-theorem.json").write_text(json.dumps(dict(identity,declaration=theorem,leaves=727,splits=726,
        axioms=sorted(axioms),fresh_output=report),indent=2)+"\n")

