"""Generate a Lean proof that the selected geometric cases cover all sixteen-point colorings."""
import argparse
from itertools import combinations
import json
import re
from pathlib import Path

def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    for name in ("tree", "selection", "out"):
        cmd.add_argument(name, type=Path)
    args = cmd.parse_args()
    forest = json.loads(args.tree.read_bytes())
    nodes, roots = dict(forest["nodes"]), forest["roots"]
    keep = set(json.loads(args.selection.read_bytes())["kept"])
    for name, v, yes, no in [("rA",557,"rB","rC"), ("rB",541,*roots[:2]), ("rC",457,*roots[2:])]:
        nodes[name] = {"split_variable":v, "children":[yes,no], "status":"split"}
    triples = list(combinations(range(16),3))
    rev = {i:1+triples.index(tuple(15-x for x in reversed(t))) for i,t in enumerate(triples,1)}
    def tr(i):
        return " ".join(map(str,triples[i-1]))
    def val(v):
        return "true" if v>0 else "false"
    def atom(v):
        return f"h {tr(abs(v))} = {val(v)}"
    def context(n, used=None):
        def binder(i):
            return f"s{i}" if used is None or f"s{i}" in used else "_"
        return " ".join(f"({binder(i)} : {atom(v)})" for i,v in enumerate(nodes[n]["units"]))
    fixed = "(h : Coloring) (hp : Packet h) (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false) (hl : h 5 6 7 = true) (hr : h 8 9 10 = true)"
    start = ["import Reflection","","/-! The selected geometric cells suffice for all colorings, by order reversal. -/","namespace W40MirrorCover", "open W40Coloring W40Reflection","",
             "private theorem divide {P : Prop} (b : Bool) (yes : b = true → P) (no : b = false → P) : P := by",
             "  cases b with | false => exact no rfl | true => exact yes rfl","", "structure Leaves : Prop where"]
    for n in sorted(keep):
        start.append(f"  {n} {fixed} {context(n)} : Outcome h")
    def children(n):
        r=nodes[n]
        if n.startswith("r"):return r["children"]
        kids=r["children"]
        return sorted(kids,key=lambda s:-nodes[s]["units"][-1])
    omitted = sorted({n for n,r in nodes.items() if r["status"]=="solved"}-keep)
    def walk(n, given, walkpath, flipped):
        r=nodes[n]
        if r["status"]=="solved":
            if flipped: assert n in keep, f"uncovered reflected path {n}"
            f=(f"leaves.{n} (mirror h) (mirror_packet hp) h78 h67 hr hl" if flipped else
               f"leaves.{n} h hp h67 h78 hl hr" if n in keep else f"cut_{n} leaves h hp h67 h78 hl hr")
            assert len(r["units"])==len(walkpath)
            return " ".join([f,*walkpath])
        v=r["split_variable"]
        w=rev[v] if flipped else v
        yes,no=children(n)
        if w in given:
            bit, term=given[w]
            return walk(yes if bit else no,given,[*walkpath,term],flipped)
        arg=f"b{len(walkpath)}"
        a=walk(yes,{**given,w:(True,arg)},[*walkpath,arg],flipped)
        b=walk(no,{**given,w:(False,arg)},[*walkpath,arg],flipped)
        return f"divide (h {tr(w)}) (fun {arg} => {a}) (fun {arg} => {b})"
    for n in omitted:
        given={abs(v):(v>0,f"s{i}") for i,v in enumerate(nodes[n]["units"])}
        term=walk("rA",given,[],True)
        used=set(re.findall(r"\bs[0-9]+\b",term))
        start+=["","set_option maxRecDepth 8192 in",f"private theorem cut_{n} (leaves : Leaves) {fixed} {context(n,used)} : Outcome h :=",
                "  outcome_of_mirror ("+term+")"]
    start+=["","set_option maxRecDepth 8192 in",f"theorem cover (leaves : Leaves) {fixed} : Outcome h :=", "  "+walk("rA",{},[],False),
            "","end W40MirrorCover","#print axioms W40MirrorCover.cover",""]
    args.out.mkdir(parents=True,exist_ok=True)
    (args.out/"MirrorCover.lean").write_text("\n".join(start))
    bind=["import MirrorCover"]+[f"import W40Leaf{n}" for n in sorted(keep)]
    bind+=["","/-! Instantiate the reflection cover with the original kernel-checked geometric implications. -/",
           "namespace W40MirrorRoot","open W40Coloring W40MirrorCover", "private theorem leaves : Leaves where"]
    bind += [f"  {n} := W40LeafSemantic.{n}" for n in sorted(keep)]
    bind += [f"theorem outcome {fixed} : Outcome h := cover leaves h hp h67 h78 hl hr","end W40MirrorRoot","#print axioms W40MirrorRoot.outcome",""]
    (args.out/"MirrorRoot.lean").write_text("\n".join(bind))
if __name__ == "__main__":main()
