"""Render geometric deletion and disjoint-row certificates as ordinary Lean theorems."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from native_project import configure

def balance(items,join):
    if len(items)==1:
        return items[0]
    mid=len(items)//2
    return join(balance(items[:mid],join),balance(items[mid:],join))

def main(build,prior,compiler,mode,custom=None):
    stock,version,restore=configure(build,prior,compiler)
    for directory,names in [
        ("lean",["TruthSelections","TruthColumns"]),
        ("halves",["AdjacentBase","AdjacentBank"]),
        ("unit",["UnitCover"]),("forest",["PhysicalTree"]),
        ("boundary",["TailOrigin"])]:
        for name in names:
            shutil.copyfile(HERE.parent/directory/(name+".lean"),build/(name+".lean"))
    restore("TailOrigin")
    population = 21 if mode in ("pilot21", "all21") else 22
    if custom is not None:
        population, raw, stem, ns = custom
        assert mode == "middle" and population in (21,22)
        all_cases = sorted((json.loads(line) for line in raw.splitlines()), key=lambda case: (case[1],case[0]))
        assert all_cases
    elif population == 21:
        plan = json.loads((HERE/"tail21/manifest.json").read_bytes())
        assert plan["certified_partition_count"] == plan["partition_count"] == 32
        assert plan["totals"]["closed"]["left_words"] == 8281508
        subprocess.run(["node", str(HERE/"close_tails.mjs"), "geometry"], check=True)
        chunks = []
        for block in plan["blocks"]:
            if block["file"] is None:
                assert block["geometry"]["roots"] == 0
                continue
            assert block["file"] == f"range-{block['block']:02}.jsonl"
            source = (HERE/"tail21"/block["file"]).read_bytes()
            assert len(source) == block["bytes"] and hashlib.sha256(source).hexdigest() == block["sha256"]
            chunks.append(source)
        raw = b"".join(chunks)
        all_cases = [json.loads(line) for line in raw.splitlines()]
        assert len(all_cases) == plan["totals"]["geometry"]["roots"] == 2265
    else:
        assert mode in ("pilot", "all")
        subprocess.run(["node",str(HERE/"verify_tail.mjs")],check=True)
        raw=(HERE/"tail22-19.jsonl").read_bytes()
        all_cases=[json.loads(line) for line in raw.splitlines()]
        assert len(all_cases)==4467
    rows=[(a,d) for d in range(1,30) for a in range(90-3*d) if a+3*d>=67]
    if mode.startswith("pilot"):
        cases=[all_cases[0],next(x for x in all_cases if any(n[1]==1 for n in x[4])),
               max(all_cases,key=lambda x:len(x[4]))]
    else:
        cases=all_cases
    if custom is None:
        stem="Tail21" if population==21 else "Tail"
        ns="Erdos142Interval90.Tail.Certified"+("21" if population==21 else "")
    def compile_module(name,imports,lines):
        header=["import "+m for m in imports]+["","namespace "+ns,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.Tail",
            "open Erdos142Interval90.UnitCover","set_option maxRecDepth 65536",
            "set_option maxHeartbeats 0",""]
        (build/(name+".lean")).write_text("\n".join(header+lines+["end "+ns])+"\n",
            encoding="utf-8",newline="\n")
        stock.kernel(build,name)
    needed=sorted({i for *_,nodes in cases for node in nodes if node[1]==0 for i in node[2:]})
    cells={n:i for i,n in enumerate(needed)}
    modules=[]
    for base in range(0,len(needed),40):
        name=f"{stem}Atoms{base//40:03}"
        lines=[]
        for id in needed[base:base+40]:
            a,d=rows[id]
            bits=sum(1<<(a+t*d) for t in range(4))
            lines.append(f"def atom{cells[id]} : Cell := fromWindow ⟨{a},{d},4,3,1⟩ {bits} "
                         "(by decide +kernel) (by decide +kernel)")
        compile_module(name,["TailOrigin"],lines)
        modules.append(name)
    atoms=", ".join(f"atom{i}" for i in range(len(needed)))
    compile_module(stem+"Bank",modules,[f"private def atoms : Array Cell := #[{atoms}]",
        "def bank (i : Nat) : Cell := atoms[i]?.getD atom0"])
    full=(1<<90)-1
    def check_group(j):
        group=cases[32*j:32*(j+1)]
        lines=[]
        for k,(left,early,available,need,nodes) in enumerate(group):
            prefix=left+(early<<45)
            low=((1<<67)-1)^prefix
            assert left.bit_count()==population and need==41-population-early.bit_count()
            for i,node in enumerate(nodes):
                mask,tag,*record=node
                no=low|(((1<<23)-1)^mask)<<67
                label=f"group{j}case{k}node{i}"
                typ=f"Upper {prefix} {no} 40"
                if tag==0:
                    ids=", ".join(str(cells[t]) for t in record)
                    lines.append(f"private theorem {label} : {typ} := "
                        f"PhysicalTree.sound bank 40 (.packing [{ids}]) {prefix} {no} (by decide +kernel)")
                else:
                    row,*children=record
                    a,d=rows[row]
                    reasons=[]
                    for site in [a+t*d for t in range(4)]:
                        if site<67:
                            assert (prefix>>site)&1
                            reasons.append("(Or.inl (by decide +kernel))")
                        else:
                            child=children.pop(0)
                            assert child<i and nodes[child][0]==mask^(1<<(site-67))
                            reasons.append(f"(Or.inr group{j}case{k}node{child})")
                    assert not children
                    lines.append(f"private theorem {label} : {typ} := "
                        f"excludeRow (a := {a}) (d := {d}) (by decide) (by decide) "+" ".join(reasons))
            assert nodes[-1][0]==available and no<=full
            lines.append(f"private theorem group{j}case{k} : Upper {prefix} (excluded {prefix}) 40 := by\n"
                f"  change Upper {prefix} {no} 40\n  exact {label}")
        words=[left+(early<<45) for left,early,*_ in group]
        lines.extend([f"def words{j} : List Nat := {words}",f"theorem bound{j} : Family words{j} := by",
            "  intro s free mem",f"  simp only [words{j},List.mem_cons,List.not_mem_nil,or_false] at mem",
            "  rcases mem with "+" | ".join(f"h{k}" for k in range(len(group)))])
        for k in range(len(group)):
            lines.append(f"  · exact originalCase free h{k} group{j}case{k}")
        name=f"{stem}Cases{j:03}"
        compile_module(name,[stem+"Bank"],lines)
        return name
    with ThreadPoolExecutor(max_workers=2) as pool:
        groups=list(pool.map(check_group,range((len(cases)+31)//32)))
    root=stem+"ResidualComplete"
    words=balance([f"words{i}" for i in range(len(groups))],lambda a,b:f"({a}++{b})")
    cert=balance([f"bound{i}" for i in range(len(groups))],lambda a,b:f"(joinFamily {a} {b})")
    compile_module(root,groups,[f"def words : List Nat := {words}",f"theorem bounded : Family words := {cert}"])
    audited=stock.audit(build,stem+"Audit",[("TailOrigin","Erdos142Interval90.Tail."+n)
        for n in ["excludeRow","originalCase","joinFamily"]]+[(root,ns+".bounded")])
    receipt={"head":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
        "mode":mode,"physical_initial67":len(cases),"geometric_nodes":sum(len(c[-1]) for c in cases),
        "certificate_file_sha256":hashlib.sha256(raw).hexdigest(),"axioms":audited,"exit_status":0}
    (build/"tail-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)
    return root, ns

if __name__=="__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:4]),sys.argv[4])
