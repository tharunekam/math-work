"""Derive a coloring theorem for an LRAT leaf using the original geometric rules."""
import argparse
import json
import re
from pathlib import Path
from compile_leaf import read_inputs, compile_step, clause_type


TAGS = {"true_cup3": 1, "false_cap4": 2, "true_cup4": 3, "false_cap5": 4}
SLOTS = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
FIXED = [(6,7,8,False),(7,8,9,False),(5,6,7,True),(8,9,10,True)]


def bs(b):
    return "true" if b else "false"


def atom(row):
    kind, coords = row["kind"], row["indices"]
    op = "color" if kind == "orientation" else f"auxiliary {TAGS[kind]}"
    return " ".join(map(str, [op, *coords]))


def rule(row, variables):
    f, i = row["family"], row["indices"]
    if f == "packet_no_aba":
        op, args = "packet", [*i[:4], SLOTS.index(tuple(i[4:7])), bs(i[7])]
    elif f == "fixed":
        op, args = "unit", [*i[:3], bs(i[3])]
    elif f == "case_unit":
        var = variables[i[0]-1]
        assert var["kind"] == "orientation"
        op, args = "unit", [*var["indices"], bs(i[1])]
    elif f in ("true_cup3_implies","true_cup4_implies","false_cap4_implies","false_cap5_implies"):
        a,b,*inner=i
        op={"true_cup3_implies":"end3True","true_cup4_implies":"end4True",
            "false_cap4_implies":"end4False","false_cap5_implies":"end5False"}[f]
        args=[a,*inner,b]
    else:
        op={"no_true_cup5":"noTrue5","no_false_cap6":"noFalse6",
            "exclude_joined44":"joined44","exclude_joined35":"joined35"}[f]
        args=i
    return "."+op+" "+" ".join(map(str,args))


def generate(tree, node, output):
    prefix=tree/(node+"-core")
    meta=json.loads(Path(str(prefix)+"-mapping.json").read_text())
    variables = meta["variables"]
    clauses=read_inputs(prefix.with_suffix(".cnf"))
    used=sorted(set(abs(lit) for clause in clauses.values() for lit in clause))
    nodes=json.loads((tree/"TREE.json").read_text())["nodes"]
    units=list(FIXED)
    for signed in nodes[node]["units"]:
        var=variables[abs(signed)-1]
        assert var["kind"]=="orientation"
        units.append((*var["indices"], signed>0))
    names=["h67","h78","hl","hr"]+[f"s{i}" for i in range(len(units)-4)]
    with output.open("w") as out:
        def emit(x): print(x,file=out)
        def specialize(s): return re.sub(r"P (\d+)",r"a\1",s)
        emit("import W40SemanticBase")
        emit("set_option maxRecDepth 100000")
        emit("set_option maxHeartbeats 0")
        emit("namespace W40LeafSemantic")
        emit("open W40Rules W40Atoms W40Coloring")
        emit(f"theorem {node} (h : Coloring) (hp : Packet h)")
        for nm,(a,b,c,sgn) in zip(names,units):
            emit(f"    ({nm} : h {a} {b} {c} = {bs(sgn)})")
        emit("    : Outcome h := by")
        emit("  apply Classical.byContradiction")
        emit("  intro hn")
        unitlist=", ".join(f"(({a}, {b}, {c}), {bs(sgn)})" for a,b,c,sgn in units)
        emit(f"  let units : List W40Rules.Unit := [{unitlist}]")
        emit("  have hu : UnitsHold h units := by")
        emit("    intro u hu")
        emit("    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu")
        emit("    rcases hu with "+" | ".join("rfl" for _ in units))
        for nm in names: emit(f"    · exact {nm}")
        emit("  exact")
        for v in used: emit(f"    let a{v} := atomValue h ({atom(variables[v-1])}) = true")
        for row in meta["clauses"]:
            cid=row["id"]
            assert clauses[cid]==row["literals"]
            expr=rule(row,variables)
            emit(f"    have c{cid} : {specialize(clause_type(clauses[cid]))} :=")
            emit(f"      sound hp hn hu ({expr}) (by decide)")
        for line in prefix.with_suffix(".lrat").read_text().splitlines():
            ints=list(map(int,line.split()))
            k=ints.index(0); cid=ints[0]; c=ints[1:k]
            steps=compile_step(c,ints[k+1:-1],clauses)
            emit(f"    have c{cid} : {specialize(clause_type(c))} :=")
            for s in steps:emit("      "+specialize(s))
            clauses[cid]=c
        assert not c
        emit(f"    c{cid}")
        emit(f"#print axioms {node}")
        emit("end W40LeafSemantic")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("tree",type=Path); p.add_argument("node"); p.add_argument("output",type=Path)
    args=p.parse_args()
    generate(args.tree,args.node,args.output)
