"""Connect all 1,206 signed-or-retained joins to the original physical seven-pin roots."""
from pathlib import Path
from collections import defaultdict
import sys,json
packet=Path(__file__).resolve().parent
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
boards=json.loads((packet/"compact-nine-observer-graphs.json").read_text())
below=defaultdict(dict)
for i,row in enumerate((packet/"compact-nine-observer-blockers.pack").read_text().splitlines()):
    r,a,b,h=map(lambda x:int(x,36),row.split("/")[:4])
    assert (b,h) not in below[r,a]
    below[r,a][b,h]=i
for r,board in enumerate(boards):
    for a,b,h in board["pairs"]:
        assert (b,h) not in below[r,a]
        below[r,a][b,h]=None
assert sum(map(len,below.values()))==1206
schedule=[]
def emit(name,deps,lines):
    schedule.append(name)
    (out/(name+".lean")).write_text("\n".join([*("import "+d for d in dict.fromkeys(deps)),
      "set_option maxRecDepth 120000","set_option maxHeartbeats 0","namespace Erdos132.SevenPinGeometry",
      "open Erdos132.UncappedObserverRegistration Erdos132.SixPinExcluded Erdos132.PackedSubword",
      *lines,"end Erdos132.SevenPinGeometry",""]),encoding="utf8", newline="\n")
for r,board in enumerate(boards):
    rr=f"{r:02}";prefix=f"CompactPhysicalR{rr}"
    w=f"(Erdos132.SevenNormalization.word7 {r})"
    db=f"Erdos132.UncappedObserverRegistration.R{r}"
    graph=f"Erdos132.CompactObservers.Class{r}.board"
    heavy=f"Erdos132.UncappedHeavyCover.R{r}"
    bank=f"Erdos132.SevenPinDirect.bank{r}";ctx=f"Erdos132.ShortStarCover.ctx{r}"
    def prop(a,v):
        return f"{graph}.edge {a} {v}.site=some {v}.hue ∨ ¬Realizes 9 5 (observerWord 9 {w} {a} {v}.site 0 {v}.hue 0 0)"
    names=[]
    for j,a in enumerate(board['stars']):
        name=prefix+f"Join{j:02}";names.append(name);cases=sorted(below[r,a].items())
        pages=sorted({i//8*8 for _,i in cases if i is not None})
        literal="["+",".join(f"⟨{b},{h}⟩" for (b,h),_ in cases)+"]"
        body=[f"private def alternatives : List Arc := {literal}",
              f"private theorem rows : Every (fun v : Arc=>{prop(a,'v')}) alternatives := by"]
        terms=[]
        for (b,h),i in cases:
            terms.append("(Or.inl (by decide))" if i is None else f"(Or.inr (signed_rejects (by decide) Erdos132.CompactNine.c{i} Erdos132.CompactNine.ok{i}))")
        body+=["  exact "+("⟨"+",".join(terms+["True.intro"])+"⟩" if terms else "True.intro"),
               f"theorem compactJoin{r}_{j} (v : Arc) (mem : v∈next {db}.bank {a}) : {prop(a,'v')} := by",
               f"  have coverage : (next {db}.bank {a}).all (fun e=>decide (e∈alternatives))=true := by decide",
               "  exact Every.member rows (of_decide_eq_true (List.all_eq_true.mp coverage v mem))",
               f"#print axioms compactJoin{r}_{j}"]
        emit(name,["CompactPhysicalPairRoot","SevenDirectWordIndex",f"CompactClassR{rr}Board",f"UncappedRegistrationR{rr}Data",*[f"CompactNineGram{p:03}" for p in pages]],body)
    member="(List.Mem.head _)"
    for _ in range(r):member="(List.mem_cons_of_mem _ "+member+")"
    body=[f"""private def anchored{r} : Registered {w} := by
  refine ⟨{bank},{ctx},?_,rfl,rfl,by decide,by decide,by decide,?_⟩
  · unfold Erdos132.ShortStarCover.allContexts
    exact {member}
  · intro s small light model
    have present:=Erdos132.SevenPinDirect.retain{r} small light model
    have share : {bank}.kept.all (fun t=>{ctx}.bank.stars.contains t)=true := by decide
    exact List.contains_iff_mem.mp (List.all_eq_true.mp share s present)

def compactRoot{r} : CompactPairRoot {w} := by
  refine ⟨anchored{r},{db}.bank,?_,{db}.firstChecked,{db}.pairPassAll,
    {db}.forbidden0,{db}.forbidden1,{graph},rfl,rfl,?_⟩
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
  · have allJoins : Every (fun a=>∀v∈next {db}.bank a,{prop('a','v')}) {db}.bank.stars :=
      ⟨{",".join([f"compactJoin{r}_{j}" for j in range(len(names))]+["True.intro"])}⟩
    intro a mem
    exact Every.member allJoins mem
#print axioms compactRoot{r}"""]
    emit(prefix+"Complete",["CompactPhysicalPairRoot","SevenDirectWordIndex",f"CompactClassR{rr}Board",f"SevenDirectR{rr}Physical",
        f"UncappedHeavyR{rr}Complete",f"UncappedHeavyR{rr}Links",f"UncappedRegistrationR{rr}Complete",
        f"UncappedRegistrationR{rr}Gram0All",f"UncappedRegistrationR{rr}Gram1All",*names],body)
(out/"CompactPhysicalPairSchedule.txt").write_text("\n".join(schedule)+"\n")
print(json.dumps({"generated_modules":len(schedule),"signed_negative_joins":722,"positive_joins":484}))
