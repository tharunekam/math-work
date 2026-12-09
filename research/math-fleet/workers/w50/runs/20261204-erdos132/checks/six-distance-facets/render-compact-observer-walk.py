"""Emit deterministic finite graphs and the original 11-, 12- and 14-point walks."""
from pathlib import Path
import json,sys
packet=Path(__file__).resolve().parent;work=Path(sys.argv[1]);work.mkdir(exist_ok=True,parents=True)
boards=json.loads((packet/"compact-nine-observer-graphs.json").read_text())
assert len(boards)==36
def tree(entries,key,value,default):
    if not entries:return default
    if len(entries)==1:return f"(if {key}={entries[0][0]} then {value(entries[0][1])} else {default})"
    m=len(entries)//2;x,v=entries[m]
    left=tree(entries[:m],key,value,default);right=tree(entries[m+1:],key,value,default)
    return f"(if {key}={x} then {value(v)} else if {key}<{x} then {left} else {right})"
names=[]
for r,b in enumerate(boards):
    n=f"CompactWalkR{r:02}";names.append(n);rows={}
    for a,v,h in b["pairs"]:
        assert v not in rows.setdefault(a,{})
        rows[a][v]=h
    body=["module","prelude","public import CompactObserverWalk","public import Init.Tactics","@[expose] public section","noncomputable section","set_option maxRecDepth 100000","set_option maxHeartbeats 0",f"namespace Erdos132.CompactObservers.R{r}","open Erdos132.CompactObservers"]
    for a,row in sorted(rows.items()):body.append(f"def row{a} (v : Nat) : Option Nat := "+tree(sorted(row.items()),"v",lambda h:f"some {h}","none"))
    body.append("def links (a v : Nat) : Option Nat := "+tree([(a,a) for a in sorted(rows)],"a",lambda a:f"row{a} v","none") if rows else "def links (_a _v : Nat) : Option Nat := none")
    body.append("def board : Board := ⟨["+",".join(b["base"])+"],["+",".join(map(str,b["stars"]))+"],links⟩")
    for size in [11,12,14]:
        test=f"(rare {size})" if size<14 else "(fun _=>false)"
        body += [f"theorem pass{size} : walk board {test} {size-7} [] board.base=true := by decide",f"#print axioms Erdos132.CompactObservers.R{r}.pass{size}"]
    body += [f"end Erdos132.CompactObservers.R{r}","end",""]
    (work/(n+".lean")).write_text("\n".join(body),encoding="utf8", newline="\n")
(work/"CompactObserverWalkSchedule.txt").write_text("\n".join(["CompactObserverWalk",*names])+"\n")
print(len(names))
