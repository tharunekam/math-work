"""Create a clause-origin certificate for an existing original-DIMACS frozen RUP proof."""
import argparse
import hashlib
import json
from pathlib import Path


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def literal(x):
    return f"({abs(x)-1}, {'true' if x > 0 else 'false'})"


def make_rows():
    clauses = []
    for name, m, polarity in (("red", 2, -1), ("blue", 16, 1)):
        for d in range(1, 277//m+1):
            for a in range(278-m*d):
                clauses.append((f".{name} {d-1} {a}", [polarity*(a+t*d+1) for t in range(m+1)]))
    for d in range(1, 140):
        clauses.append((f".pair {d-1}", [-(279-2*d), -(279-d)]))
    clauses.extend([(".end277", [-278]), (".end276", [-277]), (".witness", list(range(262,277)))])
    return clauses


def emit(inputs, batches, key, template, target, import_core=False):
    formula = (inputs / "formula.cnf").read_bytes()
    assert hashlib.sha256(formula).hexdigest() == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    rows = make_rows()
    assert [c for _, c in rows] == [list(map(int,line.split()[:-1])) for line in formula.splitlines()[1:]]
    records = [r for b in batches for r in json.loads(b.read_bytes()) if r["ledger_index"] == key]
    assert len(records) == 1
    record = records[0]
    cube = record["cube"]
    assert json.loads((inputs/"ledger.json").read_bytes())[key]["cube"] == cube
    steps = record["steps"]
    rows.extend((f".guard {literal(v)}", [v]) for v in cube)
    base = len(rows)
    used = sorted({h for _, hints in steps for h in hints if h <= base})
    names = {h:j for j,h in enumerate(used,1)}
    for j in range(1,len(steps)+1):
        names[base+j] = len(used)+j
    namespace = f"Green17Bridge.Sparse.Case{key}" if import_core else "Green17Bridge.Sparse"
    content = f"import SparseCore\n\nnamespace {namespace}\n\n" if import_core else template.read_text()
    content += f"set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
    content += f"def cube{key} : List (Literal Nat) :=\n  "+lean_list(map(literal,cube))+"\n\n"
    origins = ",\n    ".join(", ".join(rows[h-1][0] for h in used[i:i+8]) for i in range(0,len(used),8))
    content += f"def rows{key} : List Origin :=\n  ["+origins+"]\n\n"
    trace = ["("+lean_list(map(literal,c))+", "+lean_list(str(names[h]) for h in hints)+")" for c,hints in steps]
    content += f"def trace{key} : List RUP.Step :=\n  ["+",\n   ".join(trace)+"]\n\n"
    content += f"""theorem origins{key} : rows{key}.all (Origin.valid cube{key}) = true := by decide +kernel

theorem replay{key} : RUP.replay (formula rows{key}).clauses trace{key} = true := by decide +kernel

theorem excludes{key} (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube{key}) : False :=
  exclude rows{key} cube{key} trace{key} origins{key} replay{key} f hs hc

#print axioms excludes{key}

end {namespace}
"""
    target.write_text(content)
    print("case",key,"original",base,"compact rows",len(used),"cube",len(cube),"steps",len(steps),"hints",sum(len(h) for _,h in steps))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("inputs",type=Path)
    p.add_argument("template",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("key",type=int)
    p.add_argument("batches",type=Path,nargs="+")
    p.add_argument("--import-core", action="store_true", help="Import the common SparseCore module and use a case-specific namespace.")
    a=p.parse_args()
    emit(a.inputs,a.batches,a.key,a.template,a.output,a.import_core)
