"""Compile disjoint native shards and fresh-import the final real-weight theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

root = Path.cwd()
formal = root/"formal"
logs = root/"aggregate-logs"
logs.mkdir(exist_ok=True)
cache = root/"aggregate-downloads"
cache.mkdir(exist_ok=True)
src = root/"ordinary-sources"
src.mkdir(exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()

def unpack(tag, filename, destination):
    folder = cache/tag
    folder.mkdir(exist_ok=True)
    subprocess.run(["gh","run","download",os.environ["GITHUB_RUN_ID"],"--repo",os.environ["GITHUB_REPOSITORY"],
                    "--name",tag,"--dir",folder],check=True)
    files = {}
    with tarfile.open(folder/filename,"r:gz") as tar:
        for item in tar:
            name = item.name.removeprefix("./")
            if name in ("", ".") and item.isdir():
                continue
            if not item.isfile() or not re.fullmatch(r"[A-Za-z0-9_.-]+",name) or name in files:
                raise ValueError("unexpected tar member: "+item.name)
            data = tar.extractfile(item).read()
            target = destination/name
            if target.exists():
                if target.read_bytes()!=data:
                    raise ValueError("conflicting artifact: "+name)
            else:
                target.write_bytes(data)
            files[name]=sha(data)
    return files

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("phase", choices=("common","shard","final"))
cli.add_argument("--shard",type=int)
args = cli.parse_args()
src_files = unpack("ten-assembly-sources","ten-source.tar.gz",src)
plan = json.loads((src/"plan.json").read_bytes())
assert {k.removesuffix(".lean"):v for k,v in src_files.items() if k.endswith(".lean")}==plan["sources"]
assert len(plan["shards"])==12 and len(plan["aggregate"])==44
env = os.environ | json.loads((root/"support/runtime.json").read_bytes())["vars"]
version = subprocess.check_output(["lean","--version"],cwd=formal,env=env,text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
provenance = {"event":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
              "compiler":version,"source_plan":src_files["plan.json"],"checks":{}}
saved = root/"compiled"
saved.mkdir(exist_ok=True)

def check(module, make_object=True):
    path = formal/(module+".lean")
    command = ["lean","-j1"]
    if make_object:
        source = (src/(module+".lean")).read_bytes()
        assert sha(source)==plan["sources"][module]
        path.write_bytes(source)
        command += ["-o",module+".olean"]
    command.append(path.name)
    proc = subprocess.run(command,cwd=formal,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    data = proc.stdout
    (logs/(module+".log")).write_bytes(data)
    evidence = {"command":command,"exit":proc.returncode,"stdout_sha256":sha(data),"source_sha256":sha(path.read_bytes())}
    provenance["checks"][module]=evidence
    (logs/"checks.json").write_text(json.dumps(provenance,sort_keys=True)+"\n")
    if proc.returncode or re.search(rb"sorryAx|declaration uses .sorry.|error:",data):
        print(data.decode(errors="replace")[-20000:],flush=True)
        raise RuntimeError(module+" native check failed")
    if make_object:
        assert (formal/(module+".olean")).stat().st_size>0
        for suffix in (".olean",".olean.private",".olean.server",".ir"):
            f=formal/(module+suffix)
            if f.is_file():
                shutil.copyfile(f,saved/f.name)
    print(module, "passed", sha(data), flush=True)
    return data.decode()

def install(tag, expected_names):
    stage = cache/(tag+"-objects")
    stage.mkdir(exist_ok=True)
    files = unpack(tag,"compiled.tar.gz",stage)
    manifest = json.loads((stage/"manifest.json").read_bytes())
    assert manifest["event"]==provenance["event"] and manifest["run"]==provenance["run"]
    assert manifest["compiler"]==version and manifest["source_plan"]==provenance["source_plan"]
    assert set(manifest["checks"])==set(expected_names)
    assert all(row["exit"]==0 and row["source_sha256"]==plan["sources"][n]
               for n,row in manifest["checks"].items())
    assert {k:v for k,v in files.items() if k!="manifest.json"}==manifest["objects"]
    assert {k.removesuffix(".olean") for k in manifest["objects"] if k.endswith(".olean")}==set(expected_names)
    for name in manifest["objects"]:
        old=formal/name
        if old.exists():
            # The geometry checker rebuilt some shared objects. Match the
            # actual formal definition before keeping the local fresh build.
            module=name.split(".",1)[0]
            assert module in plan["shared"]
            assert sha((formal/(module+".lean")).read_bytes())==plan["sources"][module]
        else:
            shutil.copyfile(stage/name,old)

if args.phase=="common":
    ordered=plan["shared"]
elif args.phase=="shard":
    assert args.shard is not None and 0<=args.shard<len(plan["shards"])
    install("ten-assembly-common",plan["shared"])
    ordered=plan["shards"][args.shard]
else:
    assert (formal/"FifteenAssembly.olean").is_file()
    assert json.loads((root/"result/router-checks.json").read_bytes())["passed"]
    assert json.loads((root/"result/symmetry-checks.json").read_bytes())["passed"]
    install("ten-assembly-common",plan["shared"])
    for n,names in enumerate(plan["shards"]):
        install("ten-assembly-shard-"+str(n),names)
    staged=cache/"historic"
    staged.mkdir(exist_ok=True)
    archived=unpack("ten-assembly-historical","ten-archived.tar.gz",staged)
    assert archived==plan["archived"]
    for name in archived:
        assert not (formal/name).exists(), name
        shutil.copyfile(staged/name,formal/name)
    ordered=plan["remaining"]+plan["aggregate"]
for module in ordered:
    check(module)
if args.phase=="final":
    target="W160OriginalEvidence.ten_class_sparse_half"
    (formal/"FreshTenClass.lean").write_text("import OriginalTenClass\n#check "+target+"\n#print axioms "+target+"\n")
    report=check("FreshTenClass",False)
    match=re.search(re.escape("'"+target+"' depends on axioms:")+r"\s*\[([^\]]*)\]",report)
    if match:
        axioms={name.strip() for name in match.group(1).split(",") if name.strip()}
    else:
        assert "'"+target+"' does not depend on any axioms" in report
        axioms=set()
    assert axioms <= {"Classical.choice","Quot.sound","propext"}
    (logs/"fresh-theorem.json").write_text(json.dumps(dict(declaration=target, axioms=sorted(axioms),
        compiler=version, event=provenance["event"], imported_ordinary=991, symmetry_cells=15,
        fresh_output=report),indent=2)+"\n")
else:
    provenance["objects"]={p.name:sha(p.read_bytes()) for p in saved.iterdir()}
    (saved/"manifest.json").write_text(json.dumps(provenance,sort_keys=True)+"\n")
    subprocess.run(["tar","-czf","compiled.tar.gz","-C",saved,"."],check=True)
