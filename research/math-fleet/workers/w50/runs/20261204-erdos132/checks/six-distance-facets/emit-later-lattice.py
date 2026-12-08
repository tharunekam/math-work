"""Produce stock Lean squared-distance census for the 15/16-site lattice classes.

Fifteen-site coordinates are the frozen g7-v1 result.json. The two sixteen-site
sets are E1/E2, defined in Amit--Claude v3 (2026), p.1.
"""
from pathlib import Path
from collections import Counter
from itertools import combinations, product
from hashlib import sha1
import argparse
import json

p=argparse.ArgumentParser()
p.add_argument("fifteen", type=Path)
p.add_argument("out",type=Path)
args=p.parse_args()
raw=args.fifteen.read_bytes()
assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()=="93dc0f859fcef39af2b74940cb505f4f0b5ce8dc"
data=json.loads(raw)
assert len(data["sets"])==15 and data["plus"]=="the regular 15-gon"
out=args.out
out.mkdir(exist_ok=True,parents=True)
N="Erdos132.SixColourFacets.LaterLattice"
def save(name,lines):(out/(name+".lean")).write_text("\n".join(lines)+"\n")
save("LaterLatticeCore",[
    "import UpperPairClasses", "", "namespace "+N,
    "abbrev Site := Int × Int",
    "def axialSq (e : Site × Site) : Int :=",
    "  let u := e.1.1-e.2.1", "  let v := e.1.2-e.2.2", "  u*u+u*v+v*v",
    "def values (sites : List Site) : List Int :=",
    "  (Erdos132.SixColourFacets.upperPairs sites).map axialSq",
    "def lengths : List Int := [1,3,4,7,9,12,13]",
    "def frequencies (sites : List Site) : List Nat := lengths.map (values sites).count",
    "def rare (sites : List Site) : Nat := ((frequencies sites).filter (fun k => decide (0<k ∧ k≤sites.length))).length",
    "end "+N])
H=[(a,b) for a,b in product(range(-2,3),repeat=2) if a*a+a*b+b*b in (0,1,3)]
assert len(H)==13
records=[(15,i,[(int(a),int(b)) for a,b in rec["points"]],rec["census"]) for i,rec in enumerate(data["sets"])]
for rec in data["sets"]:assert [rec["A"],rec["B"],rec["C"]]==["1","1","1/2"]
records.extend([(16,1,H+[(-2,0),(-2,2),(0,-2)],None),(16,2,H+[(-2,0),(0,2),(2,-2)],None)])
mods=[]
for n,i,sites,expected in records:
    assert len(set(sites))==len(sites)==n
    def sq(p,q):
        a,b=p[0]-q[0],p[1]-q[1]
        return a*a+a*b+b*b
    vals=[sq(a,b) for a,b in combinations(sites,2)]; freq=Counter(vals)
    if expected is not None:assert {int(k):v for k,v in expected.items()}==freq
    assert sorted(freq)==[1,3,4,7,9,12,13]
    fs=[freq[k] for k in sorted(freq)]; k=sum(0<t<=n for t in fs)
    key=f"l{n}_{i}"; name=f"LaterLattice{n}Model{i:02}"
    mods.append((n,i,name,key,k))
    save(name,["import LaterLatticeCore","", "namespace "+N,
        "set_option maxRecDepth 40000","set_option maxHeartbeats 0",
        f"def {key} : List Site := {sites}",f"theorem raw_{key} : values {key} = {vals} := rfl",
        f"theorem frequencies_{key} : frequencies {key} = {fs} := by rw [frequencies,raw_{key}]; rfl",
        f"theorem live_{key} : (values {key}).all (fun t => lengths.contains t) = true := by rw [raw_{key}]; decide",
        f"theorem rare_{key} : rare {key} = {k} := by rw [rare,frequencies_{key}]; rfl",
        "end "+N, "#print axioms "+N+".frequencies_"+key,"#print axioms "+N+".live_"+key,"#print axioms "+N+".rare_"+key])
lines=["import "+m[2] for m in mods]+["", "namespace "+N]
for n in [15,16]:
    group=[m for m in mods if m[0]==n]; keys=[m[3] for m in group]; counts=[m[4] for m in group]
    lines += [f"def models{n} : List (List Site) := ["+",".join(keys)+"]",
              f"theorem complete_rare_{n} : models{n}.map rare = {counts} := by",
              f"  simp only [models{n},List.map_cons,List.map_nil,"+",".join("rare_"+k for k in keys)+"]",
              f"theorem all_lattice_{n} (P : List Site) (h : P ∈ models{n}) : 3 ≤ rare P := by",
              "  have hh := List.mem_map_of_mem (f:=rare) h",
              f"  rw [complete_rare_{n}] at hh",
              f"  have all : ({counts} : List Nat).all (fun c => decide (3≤c)) = true := by decide",
              "  exact of_decide_eq_true (List.all_eq_true.mp all _ hh)"]
lines+=["end "+N,"#print axioms "+N+".all_lattice_15","#print axioms "+N+".all_lattice_16"]
save("LaterLatticeCensus",lines)
