"""Expand the compact high-near certificate into separate kernel checks and their joins."""
import base64
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
NS="FourTermInterval.HighNear"


def make_rules(build):
    chosen=json.loads((HERE/"chosen.json").read_bytes())
    entries=[f".ap {a} {d}" for a in range(22) for d in range(1,8) if a+3*d<22]
    entries.extend(f".positive {r['mask']} {r['word']}" for r in chosen)
    assert len(entries)==2796 and len(chosen)==2726
    lines=["import HighNearCore", "",f"namespace {NS}", "set_option maxRecDepth 131072", "set_option maxHeartbeats 0",
           "private def table : Array Rule := #[", ",\n".join(entries)+"]",
           "def selectedRule (i : Nat) : Rule := table[i % 2796]!",
           "def edge (i : Nat) : Nat := (selectedRule i).mask",
           "private theorem certificate : (List.range 2796).all (fun i => (selectedRule i).valid) = true := by decide +kernel",
           "theorem rules_valid (i : Fin 2796) : (selectedRule i.val).valid = true :=",
           "  List.all_eq_true.mp certificate i.val (List.mem_range.mpr i.isLt)",
           f"end {NS}",""]
    (build/"HighNearRules.lean").write_text("\n".join(lines),encoding="utf-8",newline="\n")


def generate(build):
    raw=base64.b64decode((HERE/"high.b64").read_text().strip(),validate=True)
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
    assert cursor==len(raw)==130925 and root[1]==30943+14508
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
                         f"theorem {name} : Claim edge 9 {on} {off} := checked_claim edge {name}Tree 9 {on} {off} (by decide +kernel)")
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
        joins.append(f"private theorem {name} : Claim edge 9 {on} {off} := {use}")
        return name

    root_name=prove(root,0,0)
    pages=[]
    def module(name,imports,statements):
        lines=[*(f"import {m}" for m in imports),"",f"namespace {NS}",
               "open FourTermInterval.NearHypergraph","set_option maxHeartbeats 0",
               "set_option maxRecDepth 131072","",*statements,"",f"end {NS}",""]
        (build/(name+".lean")).write_text("\n\n".join(lines),encoding="utf-8",newline="\n")
    for first in range(0,len(micro),8):
        name=f"HighNearPage{len(pages):03}"
        module(name,["HighNearRules"],micro[first:first+8]);pages.append(name)
    module("HighNearResults",["HighNearSemantics",*pages],[
        *joins, f"theorem excluded_bound : Claim edge 9 0 0 := {root_name}",
        "theorem high_near {s : Nat → Bool} (free : Free s 22) (high : 10 ≤ count s 0 22) : Routed s := by\n"
        "  by_contra no\n"
        "  have le := excluded_bound s (avoids_of_unrouted free no) (by simp) (by simp)\n"
        "  omega",
        "#print axioms high_near"])
    return pages+["HighNearResults"]
