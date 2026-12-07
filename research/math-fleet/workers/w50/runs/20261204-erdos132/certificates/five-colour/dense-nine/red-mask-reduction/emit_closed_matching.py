"""Produce all 34 actual Euclidean two-matching contradiction theorems."""
import hashlib
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
cat,out=map(Path,sys.argv[1:3]);out.mkdir(exist_ok=True,parents=True)
def read(p,h):
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    return b.decode()
models={int(i):w for i,_,_,w in map(str.split,read(cat,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e").splitlines())}
data=json.loads(read(here/"data.json","310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c"))
ns="Erdos132.NineClosedMatching"
index=[]
for j,g in enumerate(data["double_roots"]):
    rid,mark=g["id"],g["rare"];t=95+j;f=129+j;seen={}
    cols=[3 if x==mark else seen.setdefault(x,len(seen)) for x in map(int,models[rid])]
    code=sum(v*5**i for i,v in enumerate(cols))
    writ=lambda n,v:(out/(n+".lean")).write_text("\n".join(v)+"\n",encoding="utf-8")
    E=f"(e : Embedding (board 6 {code}) d)"
    old=f"oldCounts 6 {code}"
    fam=f"family{t}";sheet=f"matching{j}";blocked=f"family{f}";R=f"trial{t}_0";S=f"masks{t}"
    lines=["import NineMatchingLeaves",f"import NineProjectedFamily{t}",f"import DoubleCoverGroup{j}",f"import NineStarLinks{f}",
      "namespace "+ns,"open Erdos132.PatternRestriction Erdos132.FiveColourRejection Erdos132.NineExteriorGeometry",
      "open Erdos132.NineMatchingSystem Erdos132.NineMatchingRows Erdos132.NineMatchingNumerics Erdos132.NineMatchingBalance",
      "open Erdos132.RedMask Erdos132.NineMaskEncoding Erdos132.NineStarLink Erdos132.NineMatchingLeaves",
      "open Erdos132.NineProjectedFamilies Erdos132.DoubleMatchingCover Erdos132.NinePhysicalWeights",
      "set_option maxRecDepth 200000","set_option maxHeartbeats 0",
      f"private theorem rows : {fam}.live.all (fun w => decide (findRow w∈{sheet}.rows))=true := by decide +kernel",
      f"private theorem covered_pairs : links {sheet} {blocked}=true := by decide +kernel",
      f"private theorem present {{d : Colouring 9 5}} (real : Realizable d) {E} (s : System e) (counts : Targets e)",
      "    (x y z : Fin 9) (hx : Fresh e x) (hy : Fresh e y) (hz : Fresh e z) (xy : x≠y) (xz : x≠z) (yz : y≠z) :",
      f"    findRow (radial e x)∈{sheet}.rows := by",
      "  have raw := (rows_and_totals e counts x y z hx hy hz xy xz yz).1",
      f"  have old : {R}.old={old} := by decide +kernel",
      f"  have allows := group_pass e s x hx {R} rfl rfl rfl old (old.symm ▸ raw)",
      f"  have keep := family{t}_physical real e x hx (group_mask e s x hx {S} rfl rfl) allows",
      "  exact of_decide_eq_true (List.all_eq_true.mp rows _ keep)",
      f"theorem impossible{j} {{d : Colouring 9 5}} (real : Realizable d) {E} (s : System e) (counts : Targets e) : False := by",
      "  obtain ⟨rem,away,_⟩ := exterior_sites (k:=3) e.site (by decide)",
      "  let key (i : Fin 3) := radial e (rem i)",
      "  have inject : Function.Injective key := by",
      "    intro i j eq","    by_contra no","    exact different_words e s (rem i) (rem j) (fun k => away k i) (fun k => away k j) (rem.injective.ne no) eq",
      "  obtain ⟨i,j,k,l,r⟩ := three_in_order key inject",
      "  let x:=rem i","  let y:=rem j","  let z:=rem k",
      "  change radial e x<radial e y at l","  change radial e y<radial e z at r",
      "  have xy : x≠y := fun eq => l.ne (congrArg (radial e) eq)",
      "  have xz : x≠z := fun eq => (l.trans r).ne (congrArg (radial e) eq)",
      "  have yz : y≠z := fun eq => r.ne (congrArg (radial e) eq)",
      "  have hx : Fresh e x := fun u => away u i","  have hy : Fresh e y := fun u => away u j","  have hz : Fresh e z := fun u => away u k",
      "  have px := present real e s counts x y z hx hy hz xy xz yz",
      "  have py := present real e s counts y x z hy hx hz xy.symm yz xz",
      "  have pz := present real e s counts z x y hz hx hy xz.symm yz.symm xy",
      "  let a : Fin 4 := ⟨(col e x y).val,last_hue e s x y hx hy xy⟩",
      "  let b : Fin 4 := ⟨(col e x z).val,last_hue e s x z hx hz xz⟩",
      "  let c : Fin 4 := ⟨(col e y z).val,last_hue e s y z hy hz yz⟩",
      "  have balance := finished e s counts x y z hx hy hz xy xz yz",
      f"  have old : {sheet}.old={old} := by decide +kernel",
      f"  have hit := triple_hit {sheet} sweep{j} _ _ _ px py pz (separated_sites e s x y z hx hy hz l r) a b c (old.symm ▸ balance)",
      "  rcases hit with h|h|h",
      *[f"  · exact pair_impossible real e {u} {v} {fu} {fv} {ne} {sheet} {blocked} rfl rfl rfl fit{f} covered_pairs h" for u,v,fu,fv,ne in [("x","y","hx","hy","xy"),("x","z","hx","hz","xz"),("y","z","hy","hz","yz")]],
      "end "+ns,f"#print axioms {ns}.impossible{j}"]
    name=f"NineClosedMatching{j}";writ(name,lines)
    index.append({"id":rid,"mark":mark,"word":code,"module":name,"single":t,"pair":f})
assert len(index)==34
words=[g["word"] for g in index]
lines=["import MarkedFourRoots",*[f"import NineClosedMatching{i}" for i in range(34)],"namespace "+ns,
       "open Erdos132.PatternRestriction Erdos132.FiveColourRejection Erdos132.NineMatchingSystem Erdos132.NineMatchingBalance Erdos132.MarkedFourRoots",
       "set_option maxRecDepth 200000","set_option maxHeartbeats 0",
       "def RuledOut (w : Nat) : Prop := ∀ {d : Colouring 9 5},Realizable d → ∀ e : Embedding (board 6 w) d,System e → Targets e → False",
       "@[expose] def words : List Nat := ["+",".join(map(str,words))+"]",
       "private theorem archived : matching.map (fun r => r.original.word)=words := by decide +kernel",
       "theorem all (w : Nat) (mem : w∈words) : RuledOut w := by",
       "  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at mem",
       "  rcases mem with "+"|".join("rfl" for _ in index),*["  · exact @impossible"+str(i) for i in range(34)],
       "theorem marked (r : Root) (member : r∈matching) : RuledOut r.original.word := by",
       "  apply all","  rw [←archived]","  exact List.mem_map.mpr ⟨r,member,rfl⟩",
       "end "+ns,"#print axioms "+ns+".all","#print axioms "+ns+".marked"]
writ("NineClosedMatchingAll",lines)
(out/"closed-matching.json").write_text(json.dumps(index,indent=2)+"\n")
