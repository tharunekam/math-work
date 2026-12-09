"""Join the 36 individual normalized seven-pin cases into the canonical finite statement."""
from pathlib import Path
import sys

destination=Path(sys.argv[1])
def emit(name,imports,body):
    prefix=["import "+i for i in dict.fromkeys(imports)]
    headings=["set_option maxHeartbeats 0","set_option maxRecDepth 120000",
              "namespace Erdos132.SevenPinGeometry", "open Finset Erdos132.UncappedObserverRegistration"]
    (destination/(name+".lean")).write_text("\n".join(prefix+headings+body+["end Erdos132.SevenPinGeometry",""]),encoding="utf8", newline="\n")
schedule=[]
for r in range(36):
    rr=f"{r:02}";name=f"UncappedCompleteSevenR{rr}";schedule.append(name)
    tree=f"Erdos132.UncappedObserverRegistration.R{r}"
    heavy=f"Erdos132.UncappedHeavyCover.R{r}"
    term=f"Erdos132.UncappedSevenFinish.Table{r}"
    index=f"Erdos132.SevenNormalization.word7 {r}"
    bank=f"Erdos132.SevenPinDirect.bank{r}";ctx=f"Erdos132.ShortStarCover.ctx{r}"
    member="(List.Mem.head _)"
    for _ in range(r):
        member="(List.mem_cons_of_mem _ "+member+")"
    imports=["UncappedSparseSevenCanonical","SevenDirectWordIndex",f"SevenDirectR{rr}Physical",
             f"UncappedHeavyR{rr}Complete",f"UncappedHeavyR{rr}Links",f"UncappedRegistrationR{rr}Complete",
             f"UncappedRegistrationR{rr}Mass",*[f"UncappedRegistrationR{rr}Gram{i}All" for i in range(3)],
             f"UncappedSevenTable{rr}Complete"]
    # Define the concrete record, retaining its computational base and light-star list.
    body=[f"""def concreteSeven{r} : Registered ({index}) := by
  refine ⟨{bank},{ctx},?_,rfl,rfl,by decide,by decide,by decide,?_⟩
  · unfold Erdos132.ShortStarCover.allContexts
    exact {member}
  · intro s small light model
    have present:=Erdos132.SevenPinDirect.retain{r} small light model
    have share : {bank}.kept.all (fun t=>{ctx}.bank.stars.contains t)=true := by decide
    exact List.contains_iff_mem.mp (List.all_eq_true.mp share s present)

theorem fullSeven{r} : Nonempty (FullSevenRoot ({index})) := by
  refine ⟨⟨concreteSeven{r},{tree}.bank,?_,?_⟩⟩
  · exact ⟨{tree}.firstChecked,{tree}.pairPassAll,{tree}.fromStarAll,
      {tree}.forbidden0,{tree}.forbidden1,{tree}.forbidden2,{tree}.budgetSound,
      {tree}.oldMass,{tree}.observedMass,{term}.complete⟩
  · refine ⟨{heavy}.bank,{heavy}.allowed,{heavy}.keys,{heavy}.completeKeys,?_,{heavy}.source,?_,?_,?_⟩
    · intro h small
      have el : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
      rcases el with rfl|rfl|rfl|rfl|rfl
      · exact {heavy}.hue0
      · exact {heavy}.hue1
      · exact {heavy}.hue2
      · exact {heavy}.hue3
      · exact {heavy}.hue4
    · decide
    · decide
    · decide
#print axioms fullSeven{r}"""]
    emit(name,imports,body)
name="UncappedSparseSevenComplete"
emit(name,[*schedule,"SevenNormAll","ElevenSparseSixComplete"],[
    "theorem fullSevenCatalog : Erdos132.SixPinExcluded.Every (fun i=>Nonempty (FullSevenRoot (Erdos132.SevenNormalization.word7 i))) (List.range 36) :=\n  ⟨"+",".join([f"fullSeven{i}" for i in range(36)]+["True.intro"])+"⟩",
    """theorem rare_at_any_sparse_seven {A B : Finset Erdos132.ScarceColourCover.Plane}
    (size : A.card=11) (palette : (Erdos132.ScarceColourCover.spectrum A).card≤5)
    (sub : B⊆A) (nr : B.card=7) (few : (Erdos132.ScarceColourCover.spectrum B).card≤4) :
    2≤(OMA.S_erdos_132.rareDistances A).card := by
  apply rare_at_sparse_seven Erdos132.DirectSixNormalization.cat4 Erdos132.DirectSixNormalization.cat5
    Erdos132.DirectSixNormalization.cat6 Erdos132.SevenNormalization.cat7
    Erdos132.DirectSixNormalization.normal4_0 Erdos132.DirectSixNormalization.normalized5
    Erdos132.DirectSixNormalization.normalized6 Erdos132.SevenNormalization.normal7 _ size palette sub nr few
  intro i hi
  exact Erdos132.SixPinExcluded.Every.member fullSevenCatalog (List.mem_range.mpr hi)
#print axioms rare_at_any_sparse_seven"""])
schedule.append(name)
(destination/"UncappedCompleteSevenSchedule.txt").write_text("\n".join(schedule)+"\n",encoding="utf8")
print(len(schedule))
