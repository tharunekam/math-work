"""Compile every source in the pinned whole-H2 tree on the native Windows kernel."""
from hashlib import sha256
from pathlib import Path
import json
import os
import runpy
import shutil
import subprocess
import sys
import time

mode, shard = sys.argv[1], int(sys.argv[2])
root = Path.cwd()
formal = root / "formal"
repo = root / "proofs"
out = root / "bundle"
out_objects, out_logs = out / "objects", out / "receipts"
for p in (out_objects, out_logs):
    p.mkdir(parents=True, exist_ok=True)
spec = json.loads(Path(__file__).with_name("windows-raw-shell-inputs.json").read_bytes())
src = repo / spec["source_directory"]
obj = formal / ".lake/build/lib/lean"
obj.mkdir(parents=True,exist_ok=True)
def git(p, *args):
    return subprocess.check_output(["git","-C",str(p),*args],text=True).strip()
def record(name, doc):
    (out_logs / (name+".json")).write_text(json.dumps(doc,indent=2)+"\n",encoding="utf-8")
assert git(repo,"rev-parse","HEAD")==spec["source"]
assert git(repo,"rev-parse","HEAD:"+spec["source_directory"])==spec["tree"]
assert git(formal,"rev-parse","HEAD")==spec["formal"]
tree={}
for line in git(repo,"ls-tree","HEAD:"+spec["source_directory"]).splitlines():
    mode_sha,path=line.split("\t")
    assert mode_sha.startswith("100644 blob ") and path.endswith(".lean")
    tree[path[:-5]]=mode_sha.split()[-1]
assert len(tree)==852
loader=root/"native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
assert git(root/"native-loader","hash-object",str(loader))=="8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
provider=runpy.run_path(str(loader))
provider["TEMP"].mkdir(exist_ok=True)
lean=provider["toolchain"]()
os.environ["PATH"]=str(lean.parent)+os.pathsep+os.environ["PATH"]
lake=lean.parent/"lake.exe"
v=subprocess.check_output([lean,"--version"],text=True).strip()
assert "4.33.1" in v and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in v
with (root/"cache.log").open("wb") as log:
    subprocess.run([lake,"exe","cache","get"],cwd=formal,stdout=log,stderr=subprocess.STDOUT,check=True)
pins={p["name"]:p["rev"] for p in json.loads((formal/"lake-manifest.json").read_bytes())["packages"] if p["type"]=="git"}
assert pins["mathlib"]=="0df444a360eaa60ab8c11dca51a86af692955474"
for name,head in pins.items():assert git(formal/".lake/packages"/name,"rev-parse","HEAD")==head
incoming=root/"incoming";accepted={}
if incoming.is_dir():
    for receipt in (incoming/"receipts").glob("stage-*.json"):
        rst=json.loads(receipt.read_bytes())
        assert rst["run"]==os.environ["GITHUB_RUN_ID"] and rst["source"]==spec["source"] and rst["tree"]==spec["tree"] and rst["exit"]==0 and rst["lean"]==v
        for name,digest in rst["objects"].items():
            assert tree[name] and name not in accepted
            original=incoming/"objects"/(name+".olean")
            assert sha256(original.read_bytes()).hexdigest()==digest
            accepted[name]=digest
    for p in (incoming/"objects").glob("*"):
        assert p.is_file() and p.name.split(".")[0] in accepted
        shutil.copy2(p,obj/p.name)
if mode=="rowbase": names=["FiniteShell","Shell16Numbers"]
elif mode=="primebase": names=["ElementaryEC","ElementaryECReplay","CertifiedProthRoots"]
elif mode=="row":
    assert "Shell16Numbers" in accepted and 0<=shard<10
    names=[f"Shell16Row{i:03}" for i in range(shard*20,min(195,(shard+1)*20))]
elif mode=="prime":
    assert "ElementaryECReplay" in accepted and 0<=shard<26
    names=[f"Shell16Prime{i:03}Checked" for i in range(shard*25,min(650,(shard+1)*25))]
elif mode=="final":
    names=["Shell16Arithmetic","Shell16Verified"]
    assert set(accepted)==set(tree)-set(names)
else:raise ValueError(mode)
made={}
def check(path,label,compile):
    argv=[str(lake),"env","lean","-DwarningAsError=true"]
    if compile:argv+=["-o",str(obj/(label+".olean"))]
    argv+=[path.name];start=time.monotonic()
    res=subprocess.run(argv,cwd=formal,capture_output=True,timeout=4500)
    stdout=res.stdout.decode("utf-8","replace");stderr=res.stderr.decode("utf-8","replace")
    record(label,{"command":argv,"file":path.name,"sha256":sha256(path.read_bytes()).hexdigest(),"stdout":stdout,"stderr":stderr,"exit":res.returncode,"seconds":time.monotonic()-start})
    print(label,res.returncode,stdout,stderr,flush=True)
    res.check_returncode()
    return stdout
for name in names:
    p=src/(name+".lean")
    assert git(repo,"hash-object",str(p))==tree[name]
    dest=formal/p.name;shutil.copyfile(p,dest)
    check(dest,name,True)
    made[name]=sha256((obj/(name+".olean")).read_bytes()).hexdigest()
    for op in obj.glob(name+".olean*"):shutil.copy2(op,out_objects/op.name)
if mode=="final":
    exports=["A154258.Shell16Table.entire_prime_square_shell","A154258.Shell16Table.palette_is_prime",
             "A154258.Shell16Table.all_inputs_of_primes","A154258.Shell16Table.cover",
             "A154258.FiniteShell.complete_shell","A154258.FiniteShell.witness_sound"]
    ap=formal/"FinalKernelAxioms.lean"
    ap.write_text("import Shell16Verified\n"+"".join("#print axioms "+n+"\n" for n in exports),encoding="utf-8")
    report=check(ap,"FinalKernelAxioms",False)
    record("final-axioms",{n:provider["axioms"](report,n) for n in exports})
record("stage-"+mode+"-"+str(shard),{"run":os.environ["GITHUB_RUN_ID"],"source":spec["source"],"tree":spec["tree"],"formal":spec["formal"],"lean":v,"pins":pins,"objects":made,"exit":0})
