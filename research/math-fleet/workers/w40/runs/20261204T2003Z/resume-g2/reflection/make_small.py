"""Generate the compact, reflected decision tree and its binding to the 106 retained geometric proofs."""
from itertools import combinations
from pathlib import Path
import argparse
import json

p=argparse.ArgumentParser(description=__doc__)
for name in ("tree","selection","output"):p.add_argument(name,type=Path)
a=p.parse_args()
forest=json.loads(a.tree.read_bytes())
keep=set(json.loads(a.selection.read_bytes())["kept"])
triples=list(combinations(range(16),3))
def tree(k):
    node=forest["nodes"][k]
    if node["status"]=="solved": return (k,)
    yes,no=sorted(node["children"],key=lambda key:-forest["nodes"][key]["units"][-1])
    return (node["split_variable"],tree(yes),tree(no))
roots=list(map(tree,forest["roots"]))
root=(557,(541,*roots[:2]),(457,*roots[2:]))
def encode(r):
    if len(r)==1:return "(.leaf "+("true" if r[0] in keep else "false")+")"
    x,y,z=triples[r[0]-1]
    return f"(.split ({x},{y},{z}) {encode(r[1])} {encode(r[2])})"
def evidence(r):
    if len(r)==1:return "(need_leaf W40LeafSemantic."+r[0]+")" if r[0] in keep else "True.intro"
    return f"⟨{evidence(r[1])},{evidence(r[2])}⟩"
pin=["import Certificate","","/-! The reflected decision tree for the canonical sixteen-point statement. -/","namespace W40SmallCover",
     "open W40Reflection W40Coloring","set_option maxRecDepth 8192 in","def tree : Plan := "+encode(root),
     "set_option maxRecDepth 16384 in","set_option maxHeartbeats 10000000 in",
     "theorem checked : separated (dropped tree []) = true := by decide +kernel",
     "theorem cover (leaves : Needed Target tree []) (h : Coloring) : Target h :=",
     "  covered Target tree leaves checked target_mirror h","end W40SmallCover","#print axioms W40SmallCover.cover",""]
a.output.mkdir(parents=True,exist_ok=True)
(a.output/"SmallCover.lean").write_text("\n".join(pin))
bind=["import SmallCover"]+["import W40Leaf"+n for n in sorted(keep)]+["","/-! Assemble the smaller reflection certificate from previously checked geometric lemmas. -/",
     "namespace W40SmallRoot","open W40Reflection W40Coloring W40SmallCover",
     "set_option maxRecDepth 16384 in","set_option maxHeartbeats 10000000 in",
     "theorem evidence : Needed Target tree [] := "+evidence(root),"theorem outcome (h : Coloring) : Target h := cover evidence h",
     "end W40SmallRoot","#print axioms W40SmallRoot.outcome",""]
(a.output/"SmallRoot.lean").write_text("\n".join(bind))
