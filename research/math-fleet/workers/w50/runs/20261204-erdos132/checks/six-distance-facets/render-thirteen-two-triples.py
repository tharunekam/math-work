"""Grade the complete 36-root six-observer graph after just two physical triple cuts."""
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent;out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
boards=json.loads((here/"compact-nine-observer-graphs.json").read_text())
schedule=["SixObserverClique"]
def emit(name,deps,namespace,lines):
    (out/(name+".lean")).write_text("\n".join(["module","prelude",*("public import "+n for n in deps),"public import Init.Tactics","@[expose] public section","noncomputable section","set_option maxRecDepth 120000","set_option maxHeartbeats 0","namespace "+namespace,"open Erdos132.SmallThirteen",*lines,"end "+namespace,"end",""]))
    schedule.append(name)
for r,b in enumerate(boards):
    rr=f"{r:02}";ns="Erdos132.CompactObservers.Class"+str(r);prefix=f"CompactThirteenR{rr}";board="CompactClassR"+rr+"Board"
    if r:
        emit(prefix+"Closed",[board,"SixObserverClique"],ns,["theorem noSix : escape board noCut 6 []=true := by decide","#print axioms noSix"])
        continue
    pages=[]
    for j,a in enumerate(b["stars"]):
        name=prefix+f"Star{j:02}";pages.append(name)
        emit(name,[board,"SixObserverClique"],ns,[f"theorem excluded{j} : escape board firstCut 5 [{a}]=true := by decide",f"#print axioms excluded{j}"])
    emit(prefix+"Closed",pages,ns,["theorem noSix : escape board firstCut 6 []=true := by","  apply separate","  intro a ha","  change a∈["+",".join(map(str,b["stars"]))+"] at ha","  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha","  rcases ha with "+"|".join("rfl" for a in b["stars"]),*[f"  · exact excluded{j}" for j in range(len(pages))],"#print axioms noSix"])
(out/"CompactThirteenSchedule.txt").write_text("\n".join(schedule)+"\n")
