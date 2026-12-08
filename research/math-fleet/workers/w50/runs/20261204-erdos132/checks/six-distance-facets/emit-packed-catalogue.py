"""Build independently importable kernel proofs for each published extension word and their aggregate.

The input is the immutable W50 source table; its pinned Git blob is checked by
emit-word-checks.py. The numeric encoding uses the same least-significant-first
three-bit edge convention as ReflectedPattern.digit.
"""
import argparse
import json
from pathlib import Path
import runpy
import tempfile

def generate(rows, out):
    ns = "Erdos132.SixColourFacets.Packed"
    out.mkdir(exist_ok=True, parents=True)
    base = ["import Init","",f"namespace {ns}","",
        "/-- Wire order is the upper-triangular edge order, first edge in the low three bits. -/",
        "def countColour (c : Nat) : Nat → Nat → Nat",
        "  | 0, _ => 0",
        "  | k+1, w => (if w%8 = c then 1 else 0) + countColour c k (w/8)","",
        "def rareCount (n w : Nat) : Nat :=",
        "  ([0,1,2,3,4,5].filter fun c =>",
        "    let k := countColour c (n*(n-1)/2) w",
        "    decide (0 < k ∧ k ≤ n)).length","",
        "set_option maxHeartbeats 0","set_option maxRecDepth 20000","",f"end {ns}",""]
    (out/"PackedColourCounter.lean").write_text("\n".join(base))
    sources = []
    family={}
    for r in rows:
        n, ix, k = r["n"], r["index"], r["rare"]
        value = sum(int(c)<<(3*i) for i,c in enumerate(r["word"]))
        name=f"PackedColourCount{n}Row{ix:02}"
        family.setdefault(n,[]).append((ix,k,value,name))
        lines=["import PackedColourCounter","",f"namespace {ns}","set_option maxHeartbeats 0","set_option maxRecDepth 20000",
               f"theorem row{n}_{ix} : rareCount {n} 0x{value:x} = {k} := rfl",
               f"end {ns}",f"#print axioms {ns}.row{n}_{ix}",""]
        (out/(name+".lean")).write_text("\n".join(lines))
        sources.append(name)
    lines=["import "+mod for mod in sources]+["",f"namespace {ns}","set_option maxHeartbeats 0","set_option maxRecDepth 20000",""]
    for n in (11,12,13,14):
        items=family.get(n,[])
        words="["+", ".join(f"0x{v:x}" for _,_,v,_ in items)+"]"
        counts="["+", ".join(str(k) for _,k,_,_ in items)+"]"
        lines+= [f"def words{n} : List Nat := {words}",
                 f"theorem counts{n} : words{n}.map (rareCount {n}) = {counts} := by"]
        if items:
            proofs=", ".join(f"row{n}_{i}" for i,_,_,_ in items)
            lines+= [f"  simp only [words{n}, List.map_cons, List.map_nil, {proofs}]"]
            lower=min(k for _,k,_,_ in items)
            lines+= [f"theorem lower{n} (w : Nat) (h : w ∈ words{n}) : {lower} ≤ rareCount {n} w := by",
                     f"  have live := List.mem_map_of_mem (f := rareCount {n}) h",
                     f"  rw [counts{n}] at live",
                     f"  have all : ({counts} : List Nat).all (fun k => decide ({lower} ≤ k)) = true := by decide",
                     "  exact of_decide_eq_true (List.all_eq_true.mp all _ live)"]
        else:lines+=["  rfl"]
        lines.append("")
    lines+=[f"end {ns}"]+[f"#print axioms {ns}.counts{n}" for n in (11,12,13,14)]+[f"#print axioms {ns}.lower{n}" for n in (11,12,13)]+[""]
    (out/"PackedColourCatalogue.lean").write_text("\n".join(lines))
    return ["PackedColourCounter",*sources,"PackedColourCatalogue"]

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("source",type=Path);p.add_argument("out",type=Path);args=p.parse_args()
    wgen=runpy.run_path(str(Path(__file__).with_name("emit-word-checks.py")))
    with tempfile.TemporaryDirectory() as scratch:
        rows=wgen["emit"](args.source,Path(scratch))
    print(json.dumps(generate(rows,args.out),indent=2))
