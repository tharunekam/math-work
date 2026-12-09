"""Instantiate the six-pin physical theorem on all 111 signed root catalogues."""
from pathlib import Path
import json
import re
import subprocess
import sys

packet=Path(__file__).resolve().parent
work=Path(sys.argv[1]).resolve()
work.mkdir(parents=True,exist_ok=True)
banks=json.loads((packet/"six-pin-banks.json").read_text())
assert len(banks)==111
witnesses=(packet/"UncappedStarBoundRows.lean").read_text()
def emit(name,imports,body):
    header=["import "+v for v in dict.fromkeys(imports)]
    header+=["set_option maxRecDepth 200000","set_option maxHeartbeats 0",
             "namespace Erdos132.SixPinMeasurements","open Finset"]
    (work/(name+".lean")).write_text("\n".join([*header,*body,"end Erdos132.SixPinMeasurements",""]),encoding="utf8", newline="\n")

roots=[]
for r,b in enumerate(banks):
    rr=f"{r:03}"
    name="UncappedCompleteSixR"+rr
    roots.append(name)
    deps=["DirectCatalogue6","UncappedSparseSixCanonical","UncappedPairWeights","SixPinPhysical"+rr+"Bound"]
    graph="Erdos132.SixPinClique.bank"+str(r)
    single="Erdos132.SixPinRules.single"+str(r)
    pair="Erdos132.SixPinPairCensus.pairBank"+str(r)
    first="Erdos132.SixPinRules"
    second="Erdos132.SixPinPairCensus"
    signed="Erdos132.SixPinExcluded"
    rows=re.search(r"^def w"+str(r)+r" : List Witness := (.+)$",witnesses,re.M)
    assert rows
    weights=[max([0]+[sum(s//(5**j)%5==c for j in range(6)) for s in b["stars"]]) for c in range(5)]
    light=all(b["base"].count(str(c))+2*weights[c]+1<=13 for c in range(5))
    body=[f"def actualSix{r} : Registered (Erdos132.DirectSixNormalization.word6 {r}) :=\n"
          f"  ⟨{single},{pair},{signed}.case{r},by decide,rfl,by decide,by decide⟩",
          f"def spokeWitnesses{r} : List Erdos132.UncappedStarBound.Witness := "+rows[1],
          f"theorem spokeBudget{r} : Erdos132.UncappedStarBound.checked {graph}.base spokeWitnesses{r}=true := by decide"]
    if light:
        body+=[f"def maxSpokes{r} (c : Nat) : Nat := ["+",".join(map(str,weights))+"][c]?.getD 6",
               f"theorem joinBudget{r} : Erdos132.UncappedPairBound.checked {graph} {r}=true :=\n"
               f"  Erdos132.UncappedPairBound.checked_of_bounded _ _ maxSpokes{r} (by decide)"]
    else:
        body+=[f"theorem joinBudget{r} : Erdos132.UncappedPairBound.checked {graph} {r}=true := by decide"]
    if r in {42,91,94,110}:
        script="render-uncapped-fast-traversal.js" if r==110 else "render-uncapped-eleven-traversal.js"
        command=["node",str(packet/script),str(r),str(work)]
        if r==110:command.append("10")
        subprocess.run(command,check=True)
        deps+=["UncappedTree"+rr+"Closed"]
        terminal=f"Erdos132.UncappedEleven.Tree{r}.complete"
    else:
        body+=[f"theorem terminal{r} : Erdos132.UncappedEleven.checked (Erdos132.UncappedEleven.extended {r} {graph})=true := by decide"]
        terminal="terminal"+str(r)
    body+=[f"theorem fullSix{r} : Nonempty (FullSixRoot {r} (Erdos132.DirectSixNormalization.word6 {r})) := by\n"
           f"  exact ⟨⟨actualSix{r},rfl,{first}.layout{r},{first}.complete{r},{second}.pairChecked{r},\n"
           f"    {signed}.columns{r},{signed}.groups{r},spokeWitnesses{r},spokeBudget{r},joinBudget{r},{terminal}⟩⟩",
           f"#print axioms fullSix{r}"]
    emit(name,deps,body)
emit("UncappedSparseSixComplete",[*roots,"DirectStep4R000Normal","DirectNormalization5","DirectNormalization6"],[
    "theorem fullSixCatalog : Erdos132.SixPinExcluded.Every (fun i=>Nonempty (FullSixRoot i (Erdos132.DirectSixNormalization.word6 i))) (List.range 111) :=\n  ⟨"+",".join([f"fullSix{i}" for i in range(111)]+["True.intro"])+"⟩",
    """theorem rare_at_any_sparse_six {A B : Finset Erdos132.ScarceColourCover.Plane}
    (size : A.card=11) (sparse : (Erdos132.ScarceColourCover.spectrum A).card≤5)
    (seven : ∀C⊆A,C.card=7 → 5≤(Erdos132.ScarceColourCover.spectrum C).card)
    (sub : B⊆A) (nr : B.card=6) (few : (Erdos132.ScarceColourCover.spectrum B).card≤4) :
    2≤(OMA.S_erdos_132.rareDistances A).card := by
  refine rare_at_sparse_six Erdos132.DirectSixNormalization.cat4 Erdos132.DirectSixNormalization.cat5
    Erdos132.DirectSixNormalization.cat6 Erdos132.DirectSixNormalization.normal4_0
    Erdos132.DirectSixNormalization.normalized5 Erdos132.DirectSixNormalization.normalized6 ?_ size sparse seven sub nr few
  intro i hi
  exact Erdos132.SixPinExcluded.Every.member fullSixCatalog (List.mem_range.mpr hi)
#print axioms rare_at_any_sparse_six"""])
print(json.dumps({"roots":len(roots),"hard_trees":[42,91,94,110]}))
