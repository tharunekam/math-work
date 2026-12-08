"""Replay the physical half-interval certificate pages with the unmodified Lean kernel."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess
import os

args=argparse.ArgumentParser(description=__doc__)
args.add_argument("source",type=Path)
args.add_argument("lean",type=Path)
args.add_argument("build",type=Path)
args.add_argument("mode",choices=("foundations","groups","join"))
args.add_argument("--shard",type=int,default=0)
args.add_argument("--shards",type=int,default=1)
args.add_argument("--memory",type=int,default=2100)
opts=args.parse_args()
lean=opts.lean.resolve()
build=opts.build.resolve()
build.mkdir(parents=True,exist_ok=True)
assert 0<=opts.shard<opts.shards<=723 and 256<=opts.memory<=6096
version=subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
source_bytes=opts.source.read_bytes()
digest=sha256(source_bytes).hexdigest()
assert digest=="efae68b0345e0f22c1ebc68d5c70055227e9136fd31d8f38756708d326d64d8e"
source=source_bytes.decode()
partition=runpy.run_path(str(Path(__file__).with_name("partition.py")))["split"]
groups, masks_digest=partition(source)
namespace="OMA.Erdos142P23.FourTermInterval.Portable23"
def save(path, data):
    path.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")

def check(name, proof, audit_count):
    src=build/(name+".lean")
    obj=build/(name+".olean")
    src.write_text(proof,encoding="utf-8",newline="\n")
    command=[str(lean),"-j1","-DwarningAsError=true",f"-M{opts.memory}","-o",obj.name,src.name]
    proc=subprocess.run(command,cwd=build,capture_output=True,text=True,
                        env={**os.environ,"LEAN_PATH":str(build)})
    success=(proc.returncode==0 and not proc.stderr and obj.is_file() and
             "sorryAx" not in proc.stdout and
             " ".join(proc.stdout.split()).count("[propext, Classical.choice, Quot.sound]")==audit_count)
    receipt={"accepted":success,"candidate_sha256":digest,"compiler":version,
             "source_sha256":sha256(src.read_bytes()).hexdigest(),"command":["lean",*command[1:]],
             "exit":proc.returncode,"stdout":proc.stdout,"stderr":proc.stderr}
    if success:
        receipt["object_sha256"]=sha256(obj.read_bytes()).hexdigest()
    return receipt

if opts.mode=="foundations":
    a=source.index("namespace OMA.")
    b=source.index("def rows000")
    proof="import Std\n"+source[a:b]+"\n#print axioms accepted\n#print axioms family_of_check\nend FourTermInterval.Portable23\nend OMA.Erdos142P23\n"
    receipt=check("KernelFoundations",proof,2)
    save(build/"foundations.json",receipt)
    print(receipt["stdout"],end="")
    if not receipt["accepted"]: raise SystemExit(1)
    raise SystemExit(0)

foundation=json.loads((build/"foundations.json").read_bytes())
assert foundation["accepted"] and foundation["compiler"]==version and foundation["candidate_sha256"]==digest
assert foundation["object_sha256"]==sha256((build/"KernelFoundations.olean").read_bytes()).hexdigest()
if opts.mode=="groups":
    a=source.index("private theorem consFamily")
    b=source.index("theorem join {xs ys",a)
    helpers=source[a:b]
    assigned=list(range(opts.shard,len(groups),opts.shards))
    accepted,failed=[],[]
    for index in assigned:
        g=groups[index]
        name=f"Group{index:03}"
        masks=g["masks"]
        formula=f"decode {len(masks)} {g['prior']} {g['payload']}"
        proof=f"""import KernelFoundations
namespace {namespace}
namespace {name}
{helpers}
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem checkedRows : Family ({formula}) := by
  repeat' apply consFamily
  all_goals first | exact nilFamily | decide +kernel

theorem physical : ∀ w ∈ {masks}, Continuation w := by
  intro w hw
  have members : ({formula}).map Prod.fst = {masks} := by decide +kernel
  rw [← members] at hw
  obtain ⟨r, hr, eqn⟩ := List.mem_map.mp hw
  exact eqn ▸ checkedRows r hr

#print axioms physical
end {name}
end {namespace}
"""
        record=check(name,proof,1)
        record.update(group=index,page=g["page"],start=g["start"],stop=g["stop"],masks=masks)
        save(build/(name+".json"),record)
        (accepted if record["accepted"] else failed).append(index)
        print(name,record["accepted"],flush=True)
        save(build/"shard.json",{"source":digest,"groups":723,"shard":opts.shard,"shards":opts.shards,
                                 "assigned":assigned,"accepted":accepted,"failed":failed})
    if failed: raise SystemExit(1)
    raise SystemExit(0)

for i,g in enumerate(groups):
    name=f"Group{i:03}"
    receipt=json.loads((build/(name+".json")).read_bytes())
    assert receipt["accepted"] and receipt["candidate_sha256"]==digest and receipt["masks"]==g["masks"]
    assert receipt["compiler"]==version and receipt["object_sha256"]==sha256((build/(name+".olean")).read_bytes()).hexdigest()
parts=[f"import Group{i:03}" for i in range(len(groups))]
parts+=["",f"namespace {namespace}.CompleteCatalogue","", "structure Checked where", "  words : List Nat",
        "  safe : ∀ w ∈ words, Continuation w", "",
        "private def append (a b : Checked) : Checked := ⟨a.words ++ b.words, by",
        "  intro w hw", "  rcases List.mem_append.mp hw with ha | hb",
        "  · exact a.safe w ha", "  · exact b.safe w hb⟩", ""]
level=[]
for i,g in enumerate(groups):
    name=f"piece{i}"
    parts.append(f"private def {name} : Checked := ⟨{g['masks']}, Group{i:03}.physical⟩")
    level.append(name)
depth=0
while len(level)>1:
    following=[]
    for i in range(0,len(level),2):
        if i+1==len(level):
            following.append(level[i])
        else:
            name=f"join{depth}_{i}"
            parts.append(f"private def {name} := append {level[i]} {level[i+1]}")
            following.append(name)
    level=following
    depth+=1
parts.extend(["",f"def words := {level[0]}.words","set_option maxRecDepth 131072 in",
              "theorem size : words.length = 2892 := by decide +kernel",
              f"theorem every : ∀ w ∈ words, Continuation w := {level[0]}.safe",
              "#print axioms every",f"end {namespace}.CompleteCatalogue",""])
receipt=check("CompleteCatalogue","\n".join(parts),1)
receipt.update(groups=723,certificates=2892,sorted_masks_sha256=masks_digest)
save(build/"complete.json",receipt)
if not receipt["accepted"]: raise SystemExit(1)
