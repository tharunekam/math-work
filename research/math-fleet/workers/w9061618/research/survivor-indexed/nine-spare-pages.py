"""Attach one kernel-checked subtree-cut or twelve-color word to each fixed ninth model."""
from argparse import ArgumentParser
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import tempfile

parser=ArgumentParser(description=__doc__)
parser.add_argument("generator",type=Path)
parser.add_argument("models",type=Path)
parser.add_argument("decisions",type=Path)
parser.add_argument("out",type=Path)
parser.add_argument("--shards",type=int,default=8)
a=parser.parse_args()
spec=spec_from_file_location("indexed",a.generator)
idx=module_from_spec(spec);spec.loader.exec_module(idx)
a.out.mkdir(parents=True,exist_ok=True)
models=json.loads(a.models.read_bytes())["models"]
decisions=json.loads(a.decisions.read_bytes())
assert len(models)==len(decisions)==156962
prefix="E19SurvivorRank9"
certificate="E19NineSpareBank"
rename=lambda name:name.replace("E19IndexedRank9",prefix)
with tempfile.TemporaryDirectory() as temporary:
    tmp=Path(temporary)
    bases,owners=idx.bank(tmp,9,models,32,16)
    for name in bases:
        (a.out/(rename(name)+".lean")).write_text(rename((tmp/(name+".lean")).read_text()))
modules=[rename(base) for base in bases]
pages=[]
audits={}
branch=lambda left,right:"(E19NineSpare.append "+left+" "+right+")"
def join(lo,hi,limit,leaf):
    return idx.expression(lo,hi,None,branch,limit,leaf)
for lo,hi in idx.segments(0,len(models),128):
    module=certificate+"Page"+str(lo)
    inner=list(idx.segments(lo,hi,32))
    imports=sorted({rename(owners[start]) for start,_ in inner})
    lines=["open E19NineSpare"]
    for start,end in inner:
        entries=[]
        for i in range(start,end):
            d=decisions[i]
            word=(".cut "+str(d[0])+" "+str(d[1])) if len(d)==2 else (".twelve "+str(d[0]))
            entries.append("("+idx.natlist(models[i])+","+word+")")
        lines.extend([f"private def entries{start} : List (List Nat × Outcome) := ["+",".join(entries)+"]",
                      f"private theorem leaf{start} : SplitList {prefix}.bank{start}to{end}.rows :=",
                      f"  E19NineSpare.page entries{start} (by decide +kernel)"])
    subtree=idx.expression(lo,hi,None,lambda l,r:"(.branch "+l+" "+r+")",32,lambda b,e:f"{prefix}.bank{b}to{e}")
    lines.extend([f"def group{lo} : Bank := "+subtree,
                  f"theorem page{lo} : SplitList group{lo}.rows :=",
                  "  "+join(lo,hi,32,lambda b,e:f"leaf{b}"),f"#print axioms page{lo}"])
    idx.write(a.out,module,["E19NineSpare",*imports],certificate,lines)
    pages.append(module);audits[module]=certificate+".page"+str(lo)
idx.write(a.out,certificate,[modules[-1],*pages],certificate,[
    f"theorem checked : E19NineSpare.SplitList {prefix}.bank.rows :=",
    "  "+join(0,len(models),128,lambda b,e:f"page{b}"),"#print axioms checked"])
audits[certificate]=certificate+".checked"
def plan(name,chosen):
    (a.out/(name+"-plan.json")).write_text(json.dumps(dict(parents=len(models),models=len(models),edges=0,
       modules=chosen,audits={m:audits[m] for m in chosen if m in audits}),indent=2)+"\n")
plan("banks",modules)
for shard in range(a.shards):
    plan(f"page-{shard}",pages[shard::a.shards])
plan("geometric-join",[certificate])
print(len(modules),"bank modules;",len(pages),"verified ninth-row palette pages")
