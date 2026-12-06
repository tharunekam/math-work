"""Verify all twelve maximal 23-site tails and all their two dense 45-site fibres."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from native_project import configure


def run(build,prior,exe):
    stock,version,restore=configure(build,prior,exe)
    folders=[HERE,HERE.parent/"lean",HERE.parent/"extrema",HERE.parent/"halves",HERE.parent/"unit"]
    checked=set()
    def stage(name):
        if name=="Std" or name in stock.BASE or name in checked:
            return
        checked.add(name)
        src=next(d/(name+".lean") for d in folders if (d/(name+".lean")).is_file())
        shutil.copyfile(src,build/src.name)
        for dep in stock.imports(src):
            stage(dep)
    stage("TwoBlockCensus")
    restore("TwoBlockCensus")
    data=json.loads((HERE/"tail14-full-fibres.json").read_bytes())
    tails=sorted(map(int,data))
    assert len(tails)==12
    space="Erdos142Interval90.TwoBlockCensus.Last14"
    def kernel(name,deps,lines):
        text=["import "+d for d in deps]+["","namespace "+space,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns",
            "open Erdos142Interval90.TwoBlockCensus","set_option maxHeartbeats 0",
            "set_option maxRecDepth 131072",""]+lines+["","end "+space,""]
        (build/(name+".lean")).write_text("\n".join(text),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    base=kernel("Tail14Classified",["TwoBlockCensus"],[
        "def tails : List Nat := "+str(tails),
        "theorem complete : validMasks 23 14 = listed tails := by decide +kernel",
        "theorem member {s : Nat → Bool} (free : Free s 45) (size : count s 22 23 = 14) : mask s 22 23 ∈ tails :=",
        "  whole_tail free size tails complete"])
    def verify(tail):
        record=data[str(tail)]
        rows=record["rows"]
        assert all(0<=a<22 and d>0 and 22<=a+3*d<45 and
                   required==sum(1<<p for p in (a,a+d,a+2*d,a+3*d) if p<22) for a,d,required in rows)
        lines=[f"def rules{tail} : List Row := ["+", ".join(f"⟨{a},{d},by decide,by decide⟩" for a,d,_ in rows)+"]"]
        for pop in (21,22):
            early=pop-14
            tag=f"K{pop}T{tail}"
            ws=record["p"+str(pop)]
            assert ws==sorted(set(ws)) and all(0<=w<2**22 and w.bit_count()==early for w in ws)
            lines += [f"def front{tag} : List Nat := "+str(ws),
                f"def whole{tag} := front{tag}.map (fun a => a+2^22*{tail})",
                f"theorem checked{tag} : viable {early} {tail} rules{tail} = listed front{tag} := by decide +kernel",
                f"theorem classified{tag} {{s : Nat → Bool}} (free : Free s 45) (total : count s 0 45 = {pop})",
                f"    (size : count s 22 23 = 14) (last : mask s 22 23 = {tail}) : mask s 0 45 ∈ whole{tag} := by",
                "  have split : count s 0 45 = count s 0 22 + count s 22 23 := count_append s 0 22 23",
                f"  exact lift last front{tag} (fibre free last (by omega) rules{tail} front{tag} checked{tag})"]
        return kernel("Tail14W"+str(tail),[base],lines)
    with ThreadPoolExecutor(max_workers=2) as pool:
        modules=list(pool.map(verify,tails))
    def make_list(values):
        if len(values)==1:
            return values[0]
        mid=len(values)//2
        return "("+make_list(values[:mid])+" ++ "+make_list(values[mid:])+")"
    def include(i,n,leaf):
        if n==1:
            return leaf
        mid=n//2
        if i<mid:
            return "(List.mem_append_left _ "+include(i,mid,leaf)+")"
        return "(List.mem_append_right _ "+include(i-mid,n-mid,leaf)+")"
    lines=[]
    for pop in (21,22):
        parts=[f"wholeK{pop}T{t}" for t in tails]
        lines += [f"def original{pop} : List Nat := "+make_list(parts),
            f"theorem all{pop} {{s : Nat → Bool}} (free : Free s 45) (total : count s 0 45 = {pop})",
            f"    (size : count s 22 23 = 14) : mask s 0 45 ∈ original{pop} := by",
            "  have last := member free size", "  unfold tails at last",
            "  simp only [List.mem_cons,List.not_mem_nil,or_false] at last",
            "  rcases last with "+" | ".join("h"+str(i) for i in range(len(tails)))]
        for i,t in enumerate(tails):
            lines.append("  · exact "+include(i,len(tails),f"(classifiedK{pop}T{t} free total size h{i})"))
    root=kernel("Tail14CensusComplete",modules,lines)
    audit=stock.audit(build,"AuditTail14Census",[(base,space+".complete"),(base,space+".member"),
        (root,space+".all21"),(root,space+".all22"),("TwoBlockCensus","Erdos142Interval90.TwoBlockCensus.fibre")])
    receipt=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
        tails=tails,profiles={p:sum(len(v["p"+str(p)]) for v in data.values()) for p in (21,22)},
        axioms=audit,exit_status=0)
    assert receipt["profiles"]=={21:3563,22:643}
    (build/"tail14-census-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)


if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]))
