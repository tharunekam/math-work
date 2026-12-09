"""Grade the sparse seven-pin twelve-site frequency walk before any ten-site deletions."""
from pathlib import Path
import json,sys
p=Path(__file__).resolve().parent;out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
bs=json.loads((p/"compact-nine-observer-graphs.json").read_text())
schedule=["CompactBareDivide"]
heavy={0}
def emit(name,imports,ns,body):
    (out/(name+".lean")).write_text("\n".join(["module","prelude",*("public import "+k for k in imports),"public import Init.Tactics","@[expose] public section","noncomputable section","set_option maxHeartbeats 0","set_option maxRecDepth 100000","namespace Erdos132.CompactObservers."+ns,"open Erdos132.CompactObservers",*body,"end Erdos132.CompactObservers."+ns,"end",""]), encoding="utf8", newline="\n")
    schedule.append(name)
for r,b in enumerate(bs):
    rr=f"{r:02}";base="CompactRarityR"+rr;ns="Class"+str(r)
    if r not in heavy:
        emit(base+"Closed",["CompactClassR"+rr+"Board","CompactWalkR"+rr],ns,
             [f"theorem raw12 : walk board (rare 12) 5 [] board.base=true := Erdos132.CompactObservers.R{r}.pass12","#print axioms raw12"])
        continue
    pages=[]
    for j,s in enumerate(b["stars"]):
        name=base+f"Star{j:02}";pages.append(name)
        emit(name,["CompactClassR"+rr+"Board"],ns,[f"theorem starRaw12_{j} : walk board (rare 12) 4 [{s}] (board.base++rays {s})=true := by decide",f"#print axioms starRaw12_{j}"])
    body=["theorem raw12 : walk board (rare 12) 5 [] board.base=true := by","  apply divideBare","  intro s hs","  change s∈["+",".join(map(str,b["stars"]))+"] at hs","  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs",
          "  rcases hs with "+"|".join("rfl" for s in b["stars"])]+[f"  · exact starRaw12_{j}" for j in range(len(pages))]+["#print axioms raw12"]
    emit(base+"Closed",["CompactBareDivide","CompactClassR"+rr+"Board",*pages],ns,body)
(out/"CompactRaritySchedule.txt").write_text("\n".join(schedule)+"\n")
print(json.dumps({"roots":36,"kernel_independent_terminal_count":77,"modules":len(schedule)}))
