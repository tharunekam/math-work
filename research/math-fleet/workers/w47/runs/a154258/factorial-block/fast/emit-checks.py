"""Emit core kernel checks for all modular arithmetic used by the Lucas certificates."""
import argparse
import json
from math import prod
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("cert",type=Path)
parser.add_argument("out",type=Path)
args=parser.parse_args()
args.out.mkdir(exist_ok=True)
cert=json.loads(args.cert.read_text())
nodes=sorted((int(p),[(int(q),int(k)) for q,k,_ in factors]) for p,factors in cert["lucas"].items())
header="""module

prelude
public import FastPower
public import Init.Data.List.Lemmas

public section
namespace A154258.Block.Lucas.Fast
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

"""
rows=[]
for p,factors in nodes:
    ps=[q for q,k in factors for _ in range(k)]
    assert prod(ps)==p-1
    a=2
    while pow(a,p-1,p)!=1 or any(pow(a,(p-1)//q,p)==1 for q,_ in factors):
        a+=1
    body=f"""theorem checks{p} :
    check {p} {a} ({p}-1) true = true ∧
    ({ps} : List Nat).all (fun q => check {p} {a} (({p}-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩
"""
    rows.append(body)
for start in range(0,len(rows),12):
    name=f"FastGroup{start//12:02d}"
    (args.out/(name+".lean")).write_text(header+"\n".join(rows[start:start+12])+"\nend A154258.Block.Lucas.Fast\n")
(args.out/"FastLargest.lean").write_text(header+rows[-1]+"\nend A154258.Block.Lucas.Fast\n")
(args.out/"FastAll.lean").write_text(header+"\n".join(rows)+"\nend A154258.Block.Lucas.Fast\n"+
    "".join(f"\n#print axioms A154258.Block.Lucas.Fast.checks{p}\n" for p,_ in nodes))
