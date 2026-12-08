"""Construct every signed seven-site root registration for the eleven-site formal theorem."""
from pathlib import Path
import json,sys
packet,work=map(Path,sys.argv[1:]);work.mkdir(exist_ok=True,parents=True)
roots=json.loads((packet/"seven-anchor-word-banks.json").read_text(encoding="utf8"))["seven"]
assert len(roots)==36
def emit(name,deps,body,marks):
    head="".join("import "+x+"\n" for x in sorted(set(deps)))
    head+="\nset_option maxRecDepth 400000\nset_option maxHeartbeats 0\nnamespace Erdos132.SevenPinGeometry\n"
    end="\nend Erdos132.SevenPinGeometry\n"+"".join("#print axioms Erdos132.SevenPinGeometry."+n+"\n" for n in marks)
    (work/(name+".lean")).write_text(head+body+end,encoding="utf8",newline="\n")
files=[];facts=[]
for r in range(36):
    m=f"SevenRegistered{r:02}";th=f"reg{r}";files.append(m);facts.append(th)
    bank=f"Erdos132.SevenPinDirect.bank{r}";ctx=f"Erdos132.ShortStarCover.ctx{r}"
    member="(List.Mem.head _)"
    for _ in range(r):member="(List.mem_cons_of_mem _ "+member+")"
    body=f"theorem {th} : Nonempty (Registered (Erdos132.SevenNormalization.word7 {r})) := by\n"
    body+=f"  refine ⟨⟨{bank},{ctx},?_,rfl,rfl,by decide,by decide,by decide,?_⟩⟩\n"
    body+="  · unfold Erdos132.ShortStarCover.allContexts\n    exact "+member+"\n"
    body+=f"  · intro s small light model\n    have retained:=Erdos132.SevenPinDirect.retain{r} small light model\n"
    body+=f"    have share : {bank}.kept.all (fun t=>{ctx}.bank.stars.contains t)=true := by decide\n"
    body+="    exact List.contains_iff_mem.mp (List.all_eq_true.mp share s retained)\n"
    emit(m,["NoSparseSevenPhysical","SevenDirectWordIndex",f"SevenDirectR{r:02}Physical"],body,[th])
body="theorem allRegistered : Erdos132.SixPinExcluded.Every (fun i=>Nonempty (Registered (Erdos132.SevenNormalization.word7 i))) (List.range 36) :=\n  ⟨"+",".join(facts+["True.intro"])+"⟩\n\n"
body+="theorem registered_index (i : Nat) (small : i<36) : Nonempty (Registered (Erdos132.SevenNormalization.word7 i)) :=\n  Erdos132.SixPinExcluded.Every.member allRegistered (List.mem_range.mpr small)\n"
emit("SevenRegisteredAll",files,body,["allRegistered","registered_index"])
print(json.dumps({"registered_seven_roots":len(files)}))
