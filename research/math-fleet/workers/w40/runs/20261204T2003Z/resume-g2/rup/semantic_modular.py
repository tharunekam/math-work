"""Emit each RUP inference as a separate theorem, to bound elaborator memory."""
import argparse
import json
import re
from pathlib import Path

from compile_leaf import clause_type, compile_step, read_inputs
from semantic_leaf import FIXED, atom, bs, rule


def generate(tree, node, output):
    core=tree/(node+"-core")
    meta=json.loads(Path(str(core)+"-mapping.json").read_text())
    var=meta["variables"]
    clauses=read_inputs(core.with_suffix(".cnf"))
    used=sorted(set(abs(lit) for row in clauses.values() for lit in row))
    units=list(FIXED)
    entry=json.loads((tree/"TREE.json").read_text())["nodes"][node]
    for value in entry["units"]:
        row=var[abs(value)-1]
        assert row["kind"]=="orientation"
        units.append((*row["indices"],value>0))
    names=["h67","h78","hl","hr"]+[f"s{i}" for i in range(len(units)-4)]
    def specialize(s):return re.sub(r"P (\d+)",r"a\1 h",s)
    def use_clauses(s):return re.sub(r"\bc(\d+)\b",r"(c\1 h hp hn hu)",s)
    with output.open("w") as out:
        def emit(s):print(s,file=out)
        emit("import W40SemanticBase\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0")
        emit(f"namespace W40LeafSemantic\nopen W40Rules W40Atoms W40Coloring\nnamespace Proof_{node}")
        unitlist=", ".join(f"(({a}, {b}, {c}), {bs(v)})" for a,b,c,v in units)
        emit(f"def units : List W40Rules.Unit := [{unitlist}]")
        for i in used:
            emit(f"abbrev a{i} (h : Coloring) : Prop := atomValue h ({atom(var[i-1])}) = true")
        emit("section")
        emit("variable (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)")
        emit("include h hp hn hu")
        for row in meta["clauses"]:
            cid=row["id"]; assert clauses[cid]==row["literals"]
            emit(f"theorem c{cid} : {specialize(clause_type(clauses[cid]))} :=")
            emit(f"  sound hp hn hu ({rule(row,var)}) (by decide)")
        for line in core.with_suffix(".lrat").read_text().splitlines():
            ints=list(map(int,line.split()))
            k=ints.index(0); cid=ints[0]; c=ints[1:k]
            steps=compile_step(c,ints[k+1:-1],clauses)
            emit(f"theorem c{cid} : {specialize(clause_type(c))} :=")
            for s in steps:emit("  "+use_clauses(specialize(s)))
            clauses[cid]=c
        assert not c
        emit(f"end\nend Proof_{node}")
        emit(f"theorem {node} (h : Coloring) (hp : Packet h)")
        for nm,(a,b,c,v) in zip(names,units):
            emit(f"    ({nm} : h {a} {b} {c} = {bs(v)})")
        emit("    : Outcome h := by")
        emit(f"  apply Classical.byContradiction\n  intro hn\n  apply Proof_{node}.c{cid} h hp hn")
        emit(f"  intro u hu\n  simp only [Proof_{node}.units, List.mem_cons, List.not_mem_nil, or_false] at hu")
        emit("  rcases hu with "+" | ".join("rfl" for _ in units))
        for nm in names:emit(f"  · exact {nm}")
        emit(f"#print axioms {node}\nend W40LeafSemantic")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree",type=Path);parser.add_argument("node");parser.add_argument("output",type=Path)
    args=parser.parse_args()
    generate(args.tree,args.node,args.output)
