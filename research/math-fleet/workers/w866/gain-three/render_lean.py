"""Render canonical Lean data and the proof that combines every finite order."""
import argparse
import csv
import hashlib
import importlib.util
from pathlib import Path

ARCHIVE = "b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1"
WITNESSES = "e5d8e838610d6459ea77605383bb5d47844650b750d59de0162947d00c4112bb"
LOW, HIGH = 100, 1026

def phase(row, recover):
    q, p, degree, polynomial, t, norm, u, v = row
    if degree != 1:
        return recover(row)[1]
    assert p == q and polynomial == 0
    start = (u,v)
    hits = []
    for exp in range(q*q-1):
        if u == 1:
            hits.append(exp)
        u,v = v,(t*v-norm*u)%q
    assert (u,v) == start and len(hits) == q
    return hits

def render(lower, certificate):
    archive = (lower / "fifth-phases-65536.txt").read_bytes()
    assert hashlib.sha256(archive).hexdigest() == ARCHIVE
    assert hashlib.sha256(certificate.read_bytes()).hexdigest() == WITNESSES
    rows = {r[0]:r for r in (tuple(map(int,l.split())) for l in archive.splitlines())}
    spec = importlib.util.spec_from_file_location("field_power", lower / "phase-integer-powers/generate_phase_integer_powers.py")
    power = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(power)
    with certificate.open() as f:
        wit = [tuple(map(int,r.values())) for r in csv.DictReader(f)]
    assert [r[0] for r in wit] == list(range(LOW,HIGH+1))
    modules = {}
    groups = {}
    orders = sorted({r[1] for r in wit})
    for i in range(0,len(orders),8):
        name = f"GainBases{orders[i]}"
        lines = ["import GainBounds", "", "namespace W866.GainThree", ""]
        for q in orders[i:i+8]:
            groups[q]=name
            marks=phase(rows[q],power.recover)
            lines.append(f"def base{q} : List ℕ := [")
            lines.append("  " + ",\n  ".join(", ".join(map(str,marks[j:j+12])) for j in range(0,q,12)) + "]\n")
        modules[name] = "\n".join(lines + ["end W866.GainThree", ""])
    blocks = []
    for i in range(0,len(wit),12):
        cases=wit[i:i+12]
        lo,hi = cases[0][0],cases[-1][0]
        name=f"GainRange{lo}"
        imports=sorted({groups[q] for _,q,_,_,_ in cases})
        lines=[*(f"import {mod}" for mod in imports),"", "namespace W866.GainThree","",
               "open W866.SidonCrops", "set_option maxRecDepth 200000",
               "set_option maxHeartbeats 50000000",""]
        for m,q,d,start,_ in cases:
            lines.extend([f"private theorem order{m} : {m} ≤ capacity (({m}-3)^2) :=",
                f"  capacity_of_certificate {m} (marks base{q} {q*q-1} {d} {start} {m}) (by decide +kernel)", ""])
        lines.extend([f"theorem range{lo} (m : ℕ) (hl : {lo} ≤ m) (hh : m ≤ {hi}) :",
                      "    m ≤ capacity ((m-3)^2) := by"])
        for m,_,_,_,_ in cases[:-1]:
            lines.extend([f"  by_cases e{m} : m = {m}",f"  · subst m; exact order{m}"])
        lines.extend([f"  have e : m = {hi} := by omega",f"  subst m",f"  exact order{hi}", ""])
        modules[name]="\n".join(lines+["end W866.GainThree",""])
        blocks.append((lo,hi))
    lines=[*(f"import GainRange{lo}" for lo,_ in blocks),
           "import FormalConjectures.ErdosProblems.«30»", "",
           "namespace W866.GainThree","", "open W866.SidonCrops",
           "set_option maxHeartbeats 4000000","",
           "theorem all_orders (m : ℕ) (hl : 100 ≤ m) (hh : m ≤ 1026) :",
           "    m ≤ capacity ((m-3)^2) := by"]
    def tree(intervals,indent):
        if len(intervals)==1:
            lo,hi=intervals[0]
            return [f"{indent}exact range{lo} m (by omega) (by omega)"]
        cut=len(intervals)//2
        high=intervals[cut-1][1]
        left=tree(intervals[:cut],indent+"  ")
        right=tree(intervals[cut:],indent+"  ")
        return [f"{indent}by_cases h{high} : m ≤ {high}",
                f"{indent}· "+left[0].lstrip(),*left[1:],
                f"{indent}· "+right[0].lstrip(),*right[1:]]
    lines.extend(tree(blocks,"  "))
    lines.extend(["", "theorem three_above_sqrt (N : ℕ) (hl : 9409 ≤ N) (hu : N ≤ 1048575) :",
                  "    N.sqrt + 3 ≤ Erdos30.h N :=", "  interval_of_orders all_orders N hl hu",
                  "", "end W866.GainThree", "", "#print axioms W866.GainThree.three_above_sqrt", ""])
    modules["GainThreeVerified"]="\n".join(lines)
    return modules

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("lower",type=Path)
    parser.add_argument("csv",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    for name,body in render(args.lower,args.csv).items():
        (args.output/(name+".lean")).write_text(body)
