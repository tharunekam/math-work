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
negative=json.loads((packet/"compact-nine-sided-triples.json").read_text())["rows"]
schedule=["CompactObserverWalk","CompactClassifiedWalk"]
for r,b in enumerate(boards):
    rr=f"{r:02}";ns=f"Erdos132.CompactObservers.Class{r}";base=f"CompactClassR{rr}"
    def emit(n,deps,body):
        head=["module","prelude",*["public import "+p for p in deps],"public import Init.Tactics","@[expose] public section","noncomputable section","set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace "+ns,"open Erdos132.CompactObservers"]
        (work/(n+".lean")).write_text("\n".join(head+body+["end "+ns,"end",""]),encoding="utf8", newline="\n");schedule.append(n)
    rows={};body=[]
    for a,w,h in b["pairs"]:
        assert w not in rows.setdefault(a,{})
        rows[a][w]=h
    for a,row in sorted(rows.items()):body.append(f"def row{a} (v : Nat) : Option Nat := "+tree(sorted(row.items()),"v",lambda h:f"some {h}","none"))
    body.append("def links (a v : Nat) : Option Nat := "+tree([(a,a) for a in sorted(rows)],"a",lambda a:f"row{a} v","none") if rows else "def links (_a _v : Nat) : Option Nat := none")
    body.append("def board : Board := ⟨["+",".join(b["base"])+"],["+",".join(map(str,b["stars"]))+"],links⟩")
    keys=sorted((((u*131072+v)*131072+w),True) for item in negative if item["r"]==r for u,v,w in [item["ss"]])
    body.append("def denied (a b c : Nat) : Bool :=\n  let k:=(a*131072+b)*131072+c\n  "+tree(keys,"k",lambda _:"true","false") if keys else "def denied (_a _b _c : Nat) := false")
    emit(base+"Board",["CompactClassifiedWalk"],body)
    endpoints=[];stars=b["stars"]
    for j,s in enumerate(stars):
        name=base+f"Star{j:02}";endpoints.append(name);checks=[]
        for n,test in [(11,"elevenProfile"),(12,"twelveProfile"),(13,"(fun _=>false)")]:
            th=f"part{n}_{j}";checks += [f"theorem {th} : grade board denied {test} {n-8} [{s}] (board.base++rays {s})=true := by decide","#print axioms "+th]
        emit(name,[base+"Board"],checks)
    body=[]
    for n,test in [(11,"elevenProfile"),(12,"twelveProfile"),(13,"(fun _=>false)")]:
        th=f"all{n}";body += [f"theorem {th} : grade board denied {test} {n-7} [] board.base=true := by","  apply divide","  intro s inside"]
        if not stars:body+=["  exact False.elim (List.not_mem_nil inside)"]
        else:
            body+=["  change s∈["+",".join(map(str,stars))+"] at inside","  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside"]
            if len(stars)==1:body+=["  subst s",f"  exact part{n}_0"]
            else:body+=["  rcases inside with "+"|".join("rfl" for _ in stars)]+[f"  · exact part{n}_{j}" for j in range(len(stars))]
        body+=["#print axioms "+th]
    emit(base+"Closed",[base+"Board",*endpoints],body)
(work/"CompactClassSchedule.txt").write_text("\n".join(schedule)+"\n")
print(json.dumps({"roots":len(boards),"modules":len(schedule),"signed_triples":len(negative)}))
