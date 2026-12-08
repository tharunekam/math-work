"""Connect every checked six-site root to the canonical eleven-point rarity geometry."""
from pathlib import Path
import json, sys
packet,work=map(Path,sys.argv[1:])
work.mkdir(parents=True,exist_ok=True)
banks=json.loads((packet/"six-pin-banks.json").read_text(encoding="utf8"))
assert len(banks)==111
prefix="Erdos132.DirectSixNormalization"
def emit(name,deps,body,marks):
    top="".join("import "+d+"\n" for d in sorted(set(deps)))
    top+="\nset_option maxHeartbeats 0\nset_option maxRecDepth 400000\nnamespace Erdos132.SixPinMeasurements\n"
    end="\nend Erdos132.SixPinMeasurements\n"+"".join("#print axioms Erdos132.SixPinMeasurements."+q+"\n" for q in marks)
    (work/(name+".lean")).write_text(top+body+end,encoding="utf8",newline="\n")

roots=[]
for r,bank in enumerate(banks):
    root=f"DirectRegistered{r:03}";roots.append(root);th=f"registered{r}"
    ns,pp="Erdos132.SixPinRules","Erdos132.SixPinPairCensus"
    body=f"theorem {th} : Nonempty (Registered ({prefix}.word6 {r})) := by\n"
    body+=f"  exact ⟨⟨{ns}.single{r},{pp}.pairBank{r},Erdos132.SixPinExcluded.case{r},"
    body+="by decide,rfl,by decide,by decide⟩⟩\n"
    emit(root,["DirectCatalogue6","NoSparseSixPhysical",f"SixPinPhysical{r:03}Bound"],body,[th])
names=[f"registered{i}" for i in range(len(roots))]
body=f"theorem all_registered : Erdos132.SixPinExcluded.Every (fun i=>Nonempty (Registered ({prefix}.word6 i))) (List.range 111) :=\n  "
body+="⟨"+", ".join(names+["True.intro"])+"⟩\n\n"
body+=f"theorem all_indices (i : Nat) (small : i<111) : Nonempty (Registered ({prefix}.word6 i)) :=\n  Erdos132.SixPinExcluded.Every.member all_registered (List.mem_range.mpr small)\n"
emit("DirectRegisteredAll",roots,body,["all_registered","all_indices"])
body=f"""open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.EndpointDeletions (regularImage)
open OMA.S_erdos_132 (pairMultiplicity)
open {prefix}

/-- All finite and geometric root hypotheses have now been discharged. -/
theorem six_of_seven (A : Finset Plane) (size : A.card=11) (five : (spectrum A).card=5)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) (cap : ∀d,pairMultiplicity A d≤13) :
    ∀B⊆A,B.card=6 → 5≤(spectrum B).card :=
  no_sparse_six cat4 cat5 cat6 normal4_0 normalized5 normalized6 all_indices A size five seven cap

theorem regular_of_seven (A : Finset Plane) (size : A.card=11) (five : (spectrum A).card=5)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) (cap : ∀d,pairMultiplicity A d≤13) :
    regularImage 11 A :=
  Erdos132.ElevenRegular.regular_of_no_sparse_six A size five (six_of_seven A size five seven cap)
"""
emit("ElevenSparseSixComplete",["DirectRegisteredAll","DirectStep4R000Normal","DirectNormalization5",
    "DirectNormalization6","CanonicalElevenRegular"],body,["six_of_seven","regular_of_seven"])
print(json.dumps({"registered_roots":len(roots),"canonical_theorems":["six_of_seven","regular_of_seven"]}))
