"""Generate independently checkable bank, page and join plans for the eighth and ninth layers."""
from argparse import ArgumentParser
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import tempfile

arg=ArgumentParser(description=__doc__)
arg.add_argument("generator",type=Path)
arg.add_argument("data",type=Path)
arg.add_argument("stage",type=Path)
arg.add_argument("rank",type=int,choices=[8,9])
arg.add_argument("--shards",type=int,default=8)
args=arg.parse_args()
assert args.shards>=1
out=args.stage;out.mkdir(exist_ok=True,parents=True)
spec=spec_from_file_location("indexed",args.generator)
idx=module_from_spec(spec);spec.loader.exec_module(idx)
r=args.rank;old=r-1
fullprefix=f"E19SurvivorRank{old}"
activeprefix=f"E19SurvivorActive{old}"
nextprefix=f"E19SurvivorRank{r}"
router=f"E19SurvivorRoute{old}"
final=f"E19Pruned{old}To{r}"
route=json.loads((args.data/f"filter-{old}.json").read_bytes())
step=json.loads((args.data/f"rank-{r}.json").read_bytes())
assert [p for p, es in step["parents"]]==route["active"]
assert len(route["routing"])==len(route["full"])
layout={7:(8,4),8:(16,16),9:(32,16)}
chunk,block=layout[r]
old_chunk,old_block=layout[old]
sub=lambda s:s.replace(f"E19IndexedRank{old}",activeprefix).replace(f"E19IndexedRank{r}",nextprefix)
def copy_modules(tmp, modules, rename):
    for m in modules:
        (out/(rename(m)+".lean")).write_text(rename((tmp/(m+".lean")).read_text()))
with tempfile.TemporaryDirectory() as path:
    tmp=Path(path)
    meta=idx.generate(tmp,r,step,chunk,block)
    copy_modules(tmp,meta["modules"],sub)
    fullmods,fullowners=idx.bank(tmp,old,route["full"],old_chunk,old_block)
    full=lambda s:s.replace(f"E19IndexedRank{old}",fullprefix)
    copy_modules(tmp,fullmods,full)
modelmods=[sub(m) for m in meta["modules"] if "Bank" in m]
witnesspages=[sub(m) for m in meta["modules"] if "Page" in m]
transition=nextprefix+"Transition"
base=[full(m) for m in fullmods]+modelmods
audits={sub(m):sub(t) for m,t in meta["audits"].items()}
addresses=idx.codebook(route["active"])
pages=[]
def region(lo,hi):return f"route{lo}to{hi}"
def route_tree(lo,hi,cut,leaf,groups):
    return idx.expression(lo,hi,leaf,lambda l,r:"(routeBranch "+l+" "+r+")",cut,groups)
# Several original bank leaves can share one module without changing the predecessor layout.
route_group=128
for outer_lo,outer_hi in idx.segments(0,len(route["full"]),route_group):
    mod=router+"Page"+str(outer_lo);th=region(outer_lo,outer_hi)
    lines=["open E19SurvivorRouter"];owners=set()
    for lo,hi in idx.segments(outer_lo,outer_hi,old_chunk):
        owners.add(full(fullowners[lo]))
        for i in range(lo,hi):
            model=route["full"][i];row=idx.natlist(model);rec=route["routing"][i]
            if "active" in rec:
                assert route["active"][rec["active"]]==model
                proof=f"keepLeaf {row} {activeprefix}.bank {addresses[tuple(model)]} (by decide +kernel)"
            else:
                proof=f"cutLeaf {row} {activeprefix}.bank {rec['colors']} {rec['code']} (by decide +kernel)"
            lines += [f"private theorem item{i} : Routed (.leaf {row}) {activeprefix}.bank :=", "  "+proof]
        section=route_tree(lo,hi,0,lambda i:"item"+str(i),None)
        lines += [f"private theorem sub{lo} : Routed {fullprefix}.bank{lo}to{hi} {activeprefix}.bank :=", "  "+section]
    old_tree=idx.expression(outer_lo,outer_hi,None,lambda l,r:"(.branch "+l+" "+r+")",old_chunk,
         lambda l,r:f"{fullprefix}.bank{l}to{r}")
    lines += [f"def group{outer_lo} : Bank := "+old_tree,
              f"theorem {th} : Routed group{outer_lo} {activeprefix}.bank :=",
              "  "+route_tree(outer_lo,outer_hi,old_chunk,None,lambda l,r:"sub"+str(l)),"#print axioms "+th]
    idx.write(out,mod,[*sorted(owners),activeprefix+"Bank","E19SurvivorRouter"],router,lines)
    pages.append(mod);audits[mod]=router+"."+th
idx.write(out,router,[fullprefix+"Bank",*pages],router,["open E19SurvivorRouter",
    f"theorem routed : Routed {fullprefix}.bank {activeprefix}.bank :=",
    "  "+route_tree(0,len(route["full"]),route_group,None,region),"#print axioms routed"])
audits[router]=router+".routed"
idx.write(out,final,[router,transition,"E19SurvivorSafety"],final,[
    "open E19SurvivorSafety E19CensusInduction",
    "theorem advance_original {m : Nat} {old : List Nat}",
    f"    (known : Alternative {fullprefix}.bank old)",
    "    (legal : Legal (m :: old)) (nd : (m :: old).Nodup) :",
    f"    Alternative {nextprefix}.bank (m :: old) :=",
    f"  advance {router}.routed {nextprefix}.transition known legal nd",
    "#print axioms advance_original"])
audits[final]=final+".advance_original"
def plan(name,modules):
    (out/(name+"-plan.json")).write_text(json.dumps(dict(parents=len(step["parents"]),models=len(step["models"]),
        edges=sum(len(es) for _,es in step["parents"]),modules=modules,
        audits={m:audits[m] for m in modules if m in audits}),indent=2)+"\n")
plan("banks",base)
for s in range(args.shards):
    plan(f"page-{s}",pages[s::args.shards]+witnesspages[s::args.shards])
plan("geometric-join",[router,transition])
plan("semantic-join",[final])
plan("join",[router,transition,final])
plan("all",base+pages+[router]+witnesspages+[transition,final])
print(dict(rank=r,full=len(route["full"]),active=len(route["active"]),children=len(step["models"]),
           banks=len(base),routePages=len(pages),extensionPages=len(witnesspages),shards=args.shards))
