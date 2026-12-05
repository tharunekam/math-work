"""Render a checkable page from the original 45-position catalogue refutation."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"search"))
from annotate_cnf import atom_text,build,origin_text,dimacs


def pair(clause):
    return tuple(sum(1<<(abs(v)-1) for v in clause if (v>0)==sign) for sign in (True,False))


def create(prefix,out):
    tags,full=build(45,23,[int(line.split()[0]) for line in (HERE.parent/"search/odd-maxima23.tsv").read_text().splitlines()])
    assert sha256(dimacs(tags,full)).hexdigest()=="c34b00639a2e90c6dffaf41cb919505e853220b15970b2b32ea17da98246d133"
    original_count=len(full)
    chains=[json.loads(line) for line in gzip.open(prefix)]
    sources=sorted({j for row in chains for j in row if j<original_count})
    used=[full[i] for i in sources]
    assert all(origin[0]!="excluded" for origin,_ in used)
    remap={n:i for i,n in enumerate(sources)}
    table=[frozenset(row) for _,row in used]
    recoded=[]
    for i,group in enumerate(chains):
        parents=[remap[j] for j in group]
        c=table[parents[0]]
        for j in parents[1:]:
            b=table[j]
            pivot,=[x for x in c if -x in b]
            c=(c-{pivot})|(b-{-pivot})
        remap[original_count+i]=len(table)
        table.append(c)
        recoded.append(parents)
    # Record only actual numeric variables, without renumbering the source DIMACS literals.
    usedvars=sorted({abs(v)-1 for _,r in used for v in r})
    rows=[]
    for o,clause in used:
        literals="["+",".join(f"({abs(v)-1},{str(v>0).lower()})" for v in clause)+"]"
        rows.append(f"  ({origin_text(o)}, {literals})")
    base=["import ResolutionGeometry","","namespace Erdos142Interval90.CataloguePrefix",
          "open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.Resolution",
          "set_option maxHeartbeats 0","set_option maxRecDepth 32768","",
          "def tags (i : Nat) : Atom := match i with"]
    base+=["  | "+str(v)+" => "+atom_text(tags[v]) for v in usedvars]
    base+=["  | _ => .point 0","","def rows : List MarkedRow := [",",\n".join(rows)+"]",
        "abbrev formula := numericFormula rows","",
        "theorem origins : rows.all (annotation 45 23 [] tags) = true := by decide +kernel",
        "theorem input_count : formula.clauses.size = "+str(len(sources))+" := by decide +kernel",
        "theorem satisfied {s : Nat → Bool} (free : Free s 45) (enough : 23 ≤ count s 0 45) :",
        "    formula.eval (fun j => atomValue s (tags j)) = true :=",
        "  eval_marked rows tags origins free enough (by simp)","","#print axioms satisfied",
        "end Erdos142Interval90.CataloguePrefix",""]
    out.mkdir(exist_ok=True,parents=True)
    (out/"CataloguePrefixInput.lean").write_text("\n".join(base))
    bits=[pair(cs) for cs in table]
    p=["import CataloguePrefixInput","import ResolutionWindows","","namespace Erdos142Interval90.CataloguePrefix",
        "open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.Resolution",
        "set_option maxHeartbeats 0","set_option maxRecDepth 32768","",
        "def vectors : Array Clause := #[",
        ",\n".join(f"  ({a},{b})" for a,b in bits)+"]",
        "def table (i : Nat) : Clause := vectors[i]?.getD taut", "",
        "def chains : Array (List Nat) := #[",",\n".join("  "+str(c) for c in recoded)+"]",
        "def parents (i : Nat) : List Nat := chains[i-"+str(len(sources))+"]?.getD []",""]
    n,k=len(sources),len(recoded)
    from render_windows import render
    modules=render(out,p,n,k)
    return {"modules":modules,"rows":n,"active_variables":len(usedvars),"original_lrat_prefix":k,"resolution_steps":sum(len(v)-1 for v in recoded),
            "input_index_sha256":sha256(json.dumps(sources,separators=(",",":")).encode()).hexdigest(),
            "input_sha256":sha256((out/"CataloguePrefixInput.lean").read_bytes()).hexdigest(),
            "page_sha256":sha256((out/"CataloguePrefixPage.lean").read_bytes()).hexdigest()}


if __name__=="__main__":print(json.dumps(create(*(Path(x) for x in sys.argv[1:])),indent=2))
