"""Render the original progression witnesses as independent Lean declarations."""
from pathlib import Path
import gzip
import json

NS="Erdos142Interval90.ExtensionClosure"
OPTIONS=["set_option maxRecDepth 65536","set_option maxHeartbeats 0"]

def branch(xs,join):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    l=branch(xs[:k],join);r=branch(xs[k:],join)
    return f"({l} ++ {r})" if join=='append' else f"(combine {l} {r})"

def generate(data,out,size=24):
    out.mkdir(exist_ok=True,parents=True)
    cases=[json.loads(s) for s in gzip.decompress(data).splitlines()]
    assert len(cases)==2892 and [r[0] for r in cases]==sorted({r[0] for r in cases})
    names=[]
    for i in range(0,len(cases),size):
        name=f"ExtensionGroup{i//size:03}";sub=cases[i:i+size];names.append(name)
        rows=[]
        for m,upper,w in sub:
            assert len({i for i,a,d in w})==len(w)
            packed=sum((a+64*d)<<(10*i) for i,a,d in w)
            rows.append(f"  ⟨{m},{upper},{packed}⟩")
        lines=["import ExtensionFamily",f"namespace {NS}.{name}",*OPTIONS,"def rows : List Entry := [",
               ",\n".join(rows)+"]","def words : List Nat := rows.map Entry.base",
               "theorem sound : Family words := check_family (by decide +kernel)",
               "#print axioms sound",f"end {NS}.{name}",""]
        (out/(name+".lean")).write_text("\n".join(lines))
    return names,[r[0] for r in cases]

def join(names,name,out,masks=None):
    lines=["import "+n for n in names]+[f"namespace {NS}.{name}",*OPTIONS,
          "def words : List Nat := "+branch([n+".words" for n in names],"append"),
          "theorem sound : Family words := "+branch([n+".sound" for n in names],"combine")]
    if masks is not None:
        lines += [f"def catalogue : List Nat := {masks}","theorem aligned : words = catalogue := by decide +kernel",
                  "theorem closed : Family catalogue := aligned ▸ sound","#print axioms closed"]
    lines += ["#print axioms sound",f"end {NS}.{name}",""]
    (out/(name+".lean")).write_text("\n".join(lines))

if __name__=="__main__":
    import sys
    generate((Path(__file__).parent/"extension-witnesses.jsonl.gz").read_bytes(),Path(sys.argv[1]))
