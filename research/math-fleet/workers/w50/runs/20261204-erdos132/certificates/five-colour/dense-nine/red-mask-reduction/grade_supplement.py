"""Verify a disjoint balanced shard of the 143 new geometric anchor tables."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

base=Path(sys.argv[1]).resolve()
pick=int(sys.argv[2])
total=8
manifest_path=Path(sys.argv[3])
assert hashlib.sha256(manifest_path.read_bytes()).hexdigest()=="a0ce6e20292cfeede454918d117355e728567f9e0a0fd988dac990db30591679"
spec=json.loads(manifest_path.read_text())
wanted=["AnchorAtlas"+str(i) for page in spec["pages"] for i in page["ids"]]
assert len(set(wanted))==len(wanted)==spec["new_anchors"]==143
all_blocks=[b for b in json.loads((base/"blocks.json").read_text()) if b["module"] in wanted]
assert sorted(b["module"] for b in all_blocks)==sorted(wanted)
# An empty list of prior spokes cannot occur for an active retained source.
assert all(b["inputs"]==4*b["rows"] and b["rows"]>0 for b in all_blocks)
bins=[[] for _ in range(total)]
load=[0]*total
for block in sorted(all_blocks,key=lambda b:(-b["inputs"],b["module"])):
    j=min(range(total),key=lambda i:(load[i],i))
    bins[j].append(block)
    load[j]+=block["inputs"]
assert sum(load)==spec["new_branches"]==27668 and all(load)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
lean=shutil.which("lean")
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
env=dict(os.environ,LEAN_PATH=str(base)+os.pathsep+os.environ.get("LEAN_PATH",""))
foundation=["CoverageCore","CoverageRows","CoverageRooted","CoverageCatalogue","ReducedExcluded","AmalgamationBatch"]
proofs=[b["module"] for b in bins[pick]]
group="SupplementalAnchorShard"+str(pick)
decls=["module",*["public import "+n for n in proofs],"public section","namespace Erdos132.Amalgamation",
       "def supplementBlocks"+str(pick)+" : List Block := ["+",".join(proofs)+"]",
       f"theorem supplementShard{pick} (b : Block) (mem : b∈supplementBlocks{pick}) (i : Fin b.parents.size) (c : Fin 4) :",
       "    coordinateTest b i.val c.val=true ∧ check b i.val c.val=true := by",
       f"  simp only [supplementBlocks{pick},List.mem_cons,List.not_mem_nil,or_false] at mem",
       "  rcases mem with "+"|".join("rfl" for n in proofs),
       *["  · exact "+n+"_verified i c" for n in proofs],
       "end Erdos132.Amalgamation",f"#print axioms Erdos132.Amalgamation.supplementShard{pick}"]
(base/(group+".lean")).write_text("\n".join(decls)+"\n")
report={"compiler":version,"selected":pick,"inputs":load[pick],"blocks":bins[pick],"modules":[]}
for name in foundation+proofs+[group]:
    source=base/(name+".lean")
    olean=base/(name+".olean")
    src=source.read_text(encoding="utf-8")
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",src),name
    command=[lean,"-j1","-o",olean.name,source.name]
    start=time.monotonic()
    print("+"," ".join(command),flush=True)
    run=subprocess.run(command,cwd=base,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8")
    print(run.stdout,flush=True)
    (base/(name+".log")).write_text(run.stdout,encoding="utf-8")
    result={"name":name,"source_sha256":sha(source),"command":command,"exit":run.returncode,
            "seconds":round(time.monotonic()-start,3),"stdout":run.stdout}
    report["modules"].append(result)
    if run.returncode==0:
        result["object_sha256"]=sha(olean)
    (base/"kernel-receipt.json").write_text(json.dumps(report,indent=2)+"\n")
    run.check_returncode()
    for target in re.findall(r"^#print axioms (\S+)",src,re.M):
        assert re.search("'"+re.escape(target)+r"' (depends on axioms:|does not depend on any axioms)",run.stdout),target
    for axioms in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",run.stdout):
        assert set(axioms.split(", "))<={"propext","Classical.choice","Quot.sound"}
