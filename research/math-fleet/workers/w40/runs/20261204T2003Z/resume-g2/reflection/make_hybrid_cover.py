"""Build a small decision-tree cover allowing the kernel-proved pair exceptions."""
import argparse
from itertools import combinations
import json
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for name in ("tree","hybrid","out"):p.add_argument(name,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
f=json.loads(a.tree.read_bytes())
keep=set(json.loads(a.hybrid.read_bytes())["objectives"]["only_unit_pairs"]["selected"])
triples=list(combinations(range(16),3));omit=[]
def shape(k):
    n=f["nodes"][k]
    if n["status"]=="solved":
        if k not in keep:omit.append(int(k[1:]))
        return ("(.leaf "+str(k in keep).lower()+")", "need_leaf W40LeafSemantic."+k if k in keep else "True.intro")
    i=n["split_variable"]
    yes,no=sorted(n["children"],key=lambda q:-f["nodes"][q]["units"][-1]);return split(i,shape(yes),shape(no))
def split(i,a,b):
    x,y,z=triples[i-1];return (f"(.split ({x},{y},{z}) {a[0]} {b[0]})","⟨"+a[1]+","+b[1]+"⟩")
aa,bb,cc,dd=map(shape,f["roots"]);tree,evidence=split(557,split(541,aa,bb),split(457,cc,dd))
cover=["import Selected61","","/-! Ninety-five geometric leaves and 61 symmetry-pair contradictions cover every coloring. -/",
       "namespace W40HybridCover","open W40Coloring W40Reflection W40PairData",
       "set_option maxRecDepth 16384 in","def tree : Plan := "+tree,
       "def nodes : List Nat := ["+",".join(map(str,omit))+"]",
       "set_option maxRecDepth 16384 in","theorem paths : dropped tree [] = nodes.map cube := by decide +kernel",
       "def ruled (n m : Nat) := incompatible (cube n) (cube m) || W40Pairs61.closed n m",
       "set_option maxRecDepth 16384 in","set_option maxHeartbeats 10000000 in",
       "theorem all_ruled : (nodes.all fun n => nodes.all (ruled n)) = true := by decide +kernel",
       """theorem cover (xs : Needed Target tree []) (h : Coloring) : Target h := by
  have emptyHolds (g : Coloring) : Holds g [] := by intro e he; cases he
  rcases classify h Target tree [] xs (emptyHolds h) with good | ⟨p,hp,sp⟩
  · exact good
  rcases classify (mirror h) Target tree [] xs (emptyHolds _) with good | ⟨q,hq,sq⟩
  · exact target_mirror h good
  rw [paths] at hp hq
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
  have coveredPair := List.all_eq_true.mp (List.all_eq_true.mp all_ruled n hn) m hm
  rcases Bool.or_eq_true_iff.mp coveredPair with split | check
  · exact False.elim (exclude sp sq split)
  · exact W40Pairs61.target check sp sq
end W40HybridCover
#print axioms W40HybridCover.cover
"""]
(a.out/"HybridCover.lean").write_text("\n".join(cover))
bind=["import HybridCover"]+["import W40Leaf"+n for n in sorted(keep)]+["","/-! Bind the 95 checked geometric lemmas to the symmetry cover. -/",
      "namespace W40HybridRoot","open W40Reflection W40Coloring W40HybridCover","set_option maxRecDepth 16384 in","set_option maxHeartbeats 10000000 in","theorem evidence : Needed Target tree [] := "+evidence,
      "theorem outcome (h : Coloring) : Target h := cover evidence h","end W40HybridRoot","#print axioms W40HybridRoot.outcome",""]
(a.out/"HybridRoot.lean").write_text("\n".join(bind))
