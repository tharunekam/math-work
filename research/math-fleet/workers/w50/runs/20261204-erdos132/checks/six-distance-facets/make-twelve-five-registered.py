"""Register the 36 seven-pin roots against their full uncapped star coverage and twelve-site proofs."""
from pathlib import Path
import json,sys
packet,output=map(Path,sys.argv[1:3]);output.mkdir(parents=True,exist_ok=True)
roots=json.loads((packet/"seven-anchor-word-banks.json").read_text(encoding="utf8"))["seven"]
def emit(name,deps,body,facts):
    top="".join("import "+s+"\n" for s in sorted(set(deps)))
    top+="\nset_option maxHeartbeats 0\nset_option maxRecDepth 400000\nnamespace Erdos132.TwelveFiveMeasurement\n"
    end="\nend Erdos132.TwelveFiveMeasurement\n"+"".join("#print axioms Erdos132.TwelveFiveMeasurement."+s+"\n" for s in facts)
    (output/(name+".lean")).write_text(top+"\n".join(body)+end,encoding="utf8",newline="\n")
allMods=[];allNames=[]
for r in range(len(roots)):
    old=f"Erdos132.SevenPinDirect.bank{r}";bank=f"Erdos132.TwelveFiveTables.grid{r}"
    uc=f"Erdos132.TwelveFiveTables.unbounded {old} {bank}.stars";pre=f"TwelveFiveR{r:02}";dep=f"SevenDirectR{r:02}"
    checks=[];modules=[]
    for first in range(0,125,10):
        m=pre+f"Unlimited{first//10:02}";modules.append(m);part=[];facts=[]
        for i in range(first,min(125,first+10)):
            name=f"unlimited{r}_{i}";checks.append(name);facts.append(name)
            part.append(f"theorem {name} : ((List.range 625).map (fun i=>i+{625*i})).all ({uc})=true := by decide")
        emit(m,["TwelveFiveCertificate",pre+"Data",dep+"Layout"],part,facts)
    proof=f"unlimited{r}";m=pre+"Unbounded"
    emit(m,["SevenDirectRanges",*modules],[f"theorem {proof} : (List.range 78125).all ({uc})=true := by\n"+
      "  rw [Erdos132.SevenPinDirect.windows]\n  simp only [List.all_append,Bool.and_self,"+",".join(checks)+"]"],[proof])
    final=pre+"Registered";name=f"registered{r}";allMods.append(final);allNames.append(name)
    content=f"theorem {name} : Nonempty (Root (Erdos132.SevenNormalization.word7 {r})) := by\n"
    content+=f"  refine ⟨⟨Erdos132.TwelveFiveTables.evidence{r},rfl,by decide,Erdos132.TwelveFiveTables.certified{r},?_⟩⟩\n"
    content+=f"  intro s small model\n  exact Erdos132.TwelveFiveTables.retain_unbounded Erdos132.SevenPinDirect.layout{r} Erdos132.SevenPinDirect.excluded{r} {proof} small model"
    emit(final,[m,"SevenDirectWordIndex",dep+"Physical",pre+"Final","TwelveFiveRigidWord"],[content],[name])
emit("TwelveFiveRegisteredAll",allMods,["theorem registered : Erdos132.SixPinExcluded.Every (fun i=>Nonempty (Root (Erdos132.SevenNormalization.word7 i))) (List.range 36) :=\n  ⟨"+
     ",".join([*allNames,"True.intro"])+"⟩","theorem root_for (i : Nat) (small : i<36) : Nonempty (Root (Erdos132.SevenNormalization.word7 i)) :=\n  Erdos132.SixPinExcluded.Every.member registered (List.mem_range.mpr small)"],["registered","root_for"])
print(json.dumps({"raw_coverage":36*78125,"additional_windows":36*125,"registered_roots":len(allMods)}))
