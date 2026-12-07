"""Emit the four right-footprint hypergraph certificates using the worker's NearHypergraph."""
import base64
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT_NS="Erdos142Interval90.RightFootprint"

def masks(source):
    data=base64.b64decode(source.read_text().strip(),validate=True)
    cursor=0
    def nat():
        nonlocal cursor
        v=shift=0
        while cursor<len(data):
            b=data[cursor]
            cursor+=1
            v+=(b&127)<<shift
            if b<128:
                return v
            shift+=7
            assert shift<56
        raise ValueError("short footprint package")
    assert (nat(),nat())==(22,20)
    for _ in range(22):
        for _ in range(nat()):
            nat()
            nat()
    for _ in range(nat()):
        nat()
    m=0
    result=[]
    for _ in range(nat()):
        m+=nat()
        nat()
        result.append(m)
    assert cursor==len(data) and len(result)==41942
    return result

def core_coordinates():
    spec=importlib.util.spec_from_file_location("far_pages",HERE.parent/"far-proof/pages.py")
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    page=-1
    weight=None
    count=0
    coords={}
    for c,k,_,size in mod.inputs():
        if k!=weight or count+size>1024:
            page+=1
            count=0
        coords.setdefault(k,[]).append((c,page))
        weight=k
        count+=size
    assert sum(map(len,coords.values()))==9593
    return coords

def rules(build,k,positive,coords):
    need=20-k
    ns=f"{ROOT_NS}.Weight{k}"
    selected=[p for p in positive if p.bit_count()<=k]
    cores=coords[need]
    aps=[(a,d) for a in range(22) for d in range(1,8) if a+3*d<22]
    total=len(aps)+len(selected)+len(cores)
    lines=["import RightRouting","import CoreFarResults","import Positive22","",f"namespace {ns}",
        "open FourTermInterval", "open FourTermInterval.HighNear (Rule)", "open Erdos142Interval90.RightFootprint",
        "set_option maxHeartbeats 0","set_option maxRecDepth 131072","abbrev Family := fun p => Positive22.member p = true",
        f"private abbrev Item := {{ p : Nat // Classified Family {need} p }}",
        "private def geom (a d : Nat) (h : 0 < d) (j : a+3*d < 22) : Item := ⟨(Rule.ap a d).mask, Or.inl ⟨a,d,h,j,rfl⟩⟩",
        "private instance : Inhabited Item := ⟨geom 0 1 (by decide) (by decide)⟩",
        f"private def excluded (p : Nat) (small : p<2^22) (h : CoreBound p {need}) : Item := ⟨p,Or.inr (Or.inr ⟨small,h⟩)⟩",
        "private def geometry : Array Item := #["+ ",\n".join(f"geom {a} {d} (by decide) (by decide)" for a,d in aps)+"]",
        "private def positives : Array Nat := #["+ ",".join(map(str,selected))+"]",
        f"private def positiveAt (i : Nat) : Nat := positives[i % {len(selected)}]!",
        f"private theorem positiveCheck : (List.range {len(selected)}).all (fun i => Positive22.member (positiveAt i)) = true := by decide +kernel",
        "private theorem positiveGood (i : Nat) : Family (positiveAt i) := by",
        f"  have h := List.all_eq_true.mp positiveCheck (i % {len(selected)}) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))",
        "  simpa only [positiveAt,Nat.mod_mod] using h",
        "private def positiveItem (i : Nat) : Item := ⟨positiveAt i, Or.inr (Or.inl (positiveGood i))⟩",
        "private def obstructions : Array Item := #["+ ",\n".join(f"excluded {c} (by decide) (corePage{p:04}_bounds ({c},{need}) (by decide +kernel))" for c,p in cores)+"]",
        f"private def item (i : Nat) : Item :=\n  let j := i % {total}\n  if j < 70 then geometry[j]! else if j < {70+len(selected)} then positiveItem (j-70) else obstructions[j-{70+len(selected)}]!",
        "def edge (i : Nat) : Nat := (item i).val",f"theorem classified (i : Nat) : Classified Family {need} (edge i) := (item i).property",
        f"end {ns}",""]
    name=f"RightWeight{k}Rules"
    (build/(name+".lean")).write_text("\n".join(lines),encoding="utf8",newline="\n")
    return name

def generate(build,k,goal):
    NS=f"{ROOT_NS}.Weight{k}"
    blobs=[]
    for p in goal["pages"]:
        b=base64.b64decode((HERE/p["file"]).read_text().strip(),validate=True)
        assert len(b)==p["bytes"] and sha256(b).hexdigest()==p["sha256"]
        blobs.append(b)
    raw=b"".join(blobs)
    assert sha256(raw).hexdigest()==goal["sha256"]
    cursor=0
    def byte():
        nonlocal cursor
        value=raw[cursor];cursor+=1;return value
    def nat():
        value=0;multiplier=1
        while True:
            b=byte();value+=(b&127)*multiplier
            if b<128:return value
            multiplier*=128
            assert multiplier<=2**28
    def parse():
        n=byte()
        if n==255:return ("b",1,nat())
        units=[(nat(),byte()) for _ in range(n)]
        tag=byte()
        if tag<32:
            a,b=parse(),parse()
            item=("s",1+a[1]+b[1],tag,a,b)
        else:
            item=("p",1,[nat() for _ in range(tag-32)])
        for row,site in reversed(units):
            item=("u",1+item[1],row,site,item)
        return item

    root=parse()
    assert cursor==len(raw)==goal["bytes"] and root[1]==goal["nodes"]+goal["units"]
    def expression(t):
        kind=t[0]
        if kind=="b":return f"(.blocked {t[2]})"
        if kind=="p":return "(.packed ["+",".join(map(str,t[2]))+"])"
        if kind=="u":return f"(.unit {t[2]} {t[3]} {expression(t[4])})"
        return f"(.split {t[2]} {expression(t[3])} {expression(t[4])})"

    micro=[]
    joins=[]
    def prove(t,on,off):
        if t[1]<=320:
            name=f"piece{len(micro):04}"
            micro.append(f"private def {name}Tree : Tree := {expression(t)}\n"
                         f"theorem {name} : Claim edge {k-1} {on} {off} := checked_claim edge {name}Tree {k-1} {on} {off} (by decide +kernel)")
            return name
        if t[0]=="u":
            row,site=t[2:4]
            child=prove(t[4],on,off|(1<<site))
            use=f"unit_claim (i := {row}) (j := {site}) (by decide +kernel) {child}"
        else:
            assert t[0]=="s"
            site=t[2]
            a=prove(t[3],on,off|(1<<site))
            b=prove(t[4],on|(1<<site),off)
            use=f"split_claim (j := {site}) {a} {b}"
        name=f"join{len(joins):04}"
        joins.append(f"private theorem {name} : Claim edge {k-1} {on} {off} := {use}")
        return name

    root_name=prove(root,0,0)
    pages=[]
    def module(name,imports,statements):
        lines=[*(f"import {m}" for m in imports),"",f"namespace {NS}",
               "open FourTermInterval.NearHypergraph","set_option maxHeartbeats 0",
               "set_option maxRecDepth 131072","",*statements,"",f"end {NS}",""]
        (build/(name+".lean")).write_text("\n\n".join(lines),encoding="utf-8",newline="\n")
    for first in range(0,len(micro),8):
        name=f"RightWeight{k}Page{len(pages):03}"
        module(name,[f"RightWeight{k}Rules"],micro[first:first+8]);pages.append(name)
    name=f"RightWeight{k}Results"
    module(name,[f"RightWeight{k}Rules",*pages],[*joins,f"theorem excluded_bound : Claim edge {k-1} 0 0 := {root_name}",
        f"theorem routes {{s : Nat → Bool}} (free : FourTermInterval.Free s 90) (near : {k} ≤ FourTermInterval.count s 45 22) (far : {20-k} ≤ FourTermInterval.count s 67 23) : {ROOT_NS}.HasFootprint s Family :=",
        f"  {ROOT_NS}.route_weight_claim free (by decide : 0 < {k}) near far edge classified excluded_bound",
        "#print axioms routes"])
    return pages+[name]

if __name__=="__main__":
    from argparse import ArgumentParser
    from shutil import copyfile
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path)
    parser.add_argument("current_worker",type=Path)
    args=parser.parse_args()
    positive=masks(args.current_worker/"native/portable21/footprint20/decision.b64")
    coords=core_coordinates()
    modules=[]
    for g in json.loads((HERE/"manifest.json").read_bytes())["goals"]:
        k=g["near"]
        modules.append(rules(args.build,k,positive,coords))
        modules.extend(generate(args.build,k,g))
    copyfile(HERE/"RightFootprintComplete.lean",args.build/"RightFootprintComplete.lean")
    for name in [*modules,"RightFootprintComplete"]:
        print(name)
