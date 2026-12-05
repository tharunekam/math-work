"""Generate original clause intervals with explicit geometric assumptions and exact support lists."""
from pathlib import Path
from generate import OPEN,OPTIONS,chain,write
from annotate_cnf import atom_text,origin_text


def wires(out,p,tags):
    ns="Erdos142Interval90."+p
    return write(out,p+"Wires",["import GeometrySegments",f"namespace {ns}",OPEN,*OPTIONS,
          "def wireTable : Array Atom := #[",",\n".join("  "+atom_text(t) for t in tags)+"]",
          "def tags (i : Nat) : Atom := wireTable[i]?.getD (.point 0)",f"end {ns}"])


def original(out,p,n,k,first,rows,ordinal):
    ns="Erdos142Interval90."+p;local=f"Input{ordinal:04}";name=p+local
    masks=[origin[1] for origin,_ in rows if origin[0]=="excluded"]
    values=[]
    for origin,row in rows:
        lits=",".join(f"({abs(v)-1},{str(v>0).lower()})" for v in row)
        values.append(f"  ({origin_text(origin)},[{lits}])")
    size=len(rows)
    lines=["import "+p+"Table","import "+p+"Wires",f"namespace {ns}.{local}",OPEN,*OPTIONS,
           f"def words : List Nat := {masks}","def rows : List MarkedRow := [",",\n".join(values)+"]",
           f"private theorem legal : rows.all (annotation {n} {k} words tags) = true := by decide +kernel",
           f"private theorem aligned : Window (fun j => table ({first}+j) == fromFormula (numericFormula rows) j) 0 {size} :=",
           f"  window_of_all _ 0 {size} (by decide +kernel)",
           f"theorem sound : Geometric table tags {n} {k} {first} {first+size} words :=",
           f"  geometric_inputs (amount := {size}) rows legal (by decide +kernel) aligned",
           "#print axioms sound",f"end {ns}.{local}"]
    write(out,name,lines)
    return dict(module=name,local=local,first=first,stop=first+size,words=masks)


def merged(out,p,n,k,rows,ordinal,geometry):
    ns="Erdos142Interval90."+p
    label=("Sources" if geometry else "Steps")+f"{ordinal:03}"
    name=p+label
    lines=["import "+r["module"] for r in rows]+[f"namespace {ns}.{label}",OPEN,*OPTIONS]
    start,end=rows[0]["first"],rows[-1]["stop"]
    assert all(a["stop"]==b["first"] for a,b in zip(rows,rows[1:]))
    if geometry:
        def cat(rs):
            if len(rs)==1:return rs[0]["local"]+".words"
            mid=len(rs)//2;return f"({cat(rs[:mid])} ++ {cat(rs[mid:])})"
        lines.extend(["def words : List Nat := "+cat(rows),
              f"theorem sound : Geometric table tags {n} {k} {start} {end} words :=",
              "  "+chain([r["local"]+".sound" for r in rows],"join_geometry")])
    else:
        lines.extend([f"theorem sound : Segment table {start} {end} :=",
              "  "+chain([r["local"]+".sound" for r in rows],"combine_segments")])
    lines+=["#print axioms sound",f"end {ns}.{label}"]
    write(out,name,lines)
    return dict(module=name,local=label,first=start,stop=end)


def finish(out,p,n,k,source,proof,masks):
    ns="Erdos142Interval90."+p+".GeometricCoverage";name=p+"Coverage"
    assert source["first"]==0 and proof["first"]==source["stop"]
    stop=proof["stop"];root=source["local"]
    lines=["import "+source["module"],"import "+proof["module"],f"namespace {ns}",OPEN,*OPTIONS,
          f"def catalogue : List Nat := {masks}",
          f"private theorem same : {root}.words = catalogue := by decide +kernel",
          f"theorem covered {{s : Nat → Bool}} (free : Free s {n}) (enough : {k} ≤ count s 0 {n}) :",
          f"    ∃ m ∈ catalogue, Contains s {n} m := by",
          f"  rw [←same]",f"  exact coverage_by_segments {root}.sound {proof['local']}.sound",
          f"    (last := {stop-1}) (by decide) (by decide +kernel) free enough",
          "#print axioms covered",f"end {ns}"]
    write(out,name,lines);return name
