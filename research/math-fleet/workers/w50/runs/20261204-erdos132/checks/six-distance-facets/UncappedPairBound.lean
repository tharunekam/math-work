import SixPinClique
import Init.Data.List.Count

namespace Erdos132.UncappedPairBound
open Erdos132.SixPinClique (Bank)

def spokes (s : Nat) : List Nat := (List.range 6).map (fun i=>s/5^i%5)
def charge (c join : Nat) : Nat := if join=c then 1 else 0
def joined (b : Bank) (s t hue : Nat) :=
  b.base++spokes s++spokes t++[hue]
def deleteZero (b : Bank) (s t hue : Nat) :=
  b.base.drop 5++(spokes s).drop 1++(spokes t).drop 1++[hue]
def special (i s t hue : Nat) : Bool :=
  decide (i=4 ∧ s=2586 ∧ t=12882 ∧ hue=0)

def cases (b : Bank) (i c : Nat) (v w : Nat × Nat) : Bool :=
  if v.1<w.1 then
    let total:=b.base.count c+v.2+w.2
    if total+1≤13 then true else
      (List.range 5).all (fun hue=>decide (total+charge c hue≤13) ||
        (special i v.1 w.1 hue ||
        (List.range 5).any (fun d=>!(deleteZero b v.1 w.1 hue).contains d)))
  else true

def tags (b : Bank) (c : Nat) := b.stars.map (fun s=>(s,(spokes s).count c))
def checked (b : Bank) (i : Nat) : Bool :=
  (List.range 5).all fun c=>(tags b c).all (fun v=>(tags b c).all (cases b i c v))

private theorem or_cases {a b : Bool} (given : (a || b)=true) : a=true ∨ b=true := by
  cases a <;> cases b <;> simp_all

theorem joined_count (b : Bank) (s t hue c : Nat) :
    (joined b s t hue).count c=b.base.count c+(spokes s).count c+(spokes t).count c+charge c hue := by
  rcases Decidable.em (hue=c) with hit|hit
  · subst hue
    simp [joined,charge,List.count_append,Nat.add_assoc]
  · simp [joined,charge,List.count_append,List.count_cons_of_ne hit,hit,Nat.add_assoc]

/-- Every heavy eight-site extension with a fully five-hue deletion of site zero
is the single exceptional pair. All other deletions need no hypothesis here. -/
theorem local_alternative (b : Bank) (i : Nat) (green : checked b i=true)
    (s t hue c : Nat) (hs : s∈b.stars) (ht : t∈b.stars) (order : s<t)
    (hueBound : hue<5) (small : c<5) (live : ∀d<5,d∈deleteZero b s t hue) :
    (joined b s t hue).count c≤13 ∨ special i s t hue=true := by
  have present {u} (hu : u∈b.stars) : (u,(spokes u).count c)∈tags b c :=
    List.mem_map.mpr ⟨u,hu,rfl⟩
  have rows:=List.all_eq_true.mp green c (List.mem_range.mpr small)
  have columns:=List.all_eq_true.mp rows _ (present hs)
  have yes:=List.all_eq_true.mp columns _ (present ht)
  let total:=b.base.count c+(spokes s).count c+(spokes t).count c
  have chargeBound : charge c hue≤1 := by unfold charge; split <;> decide
  rw [joined_count]
  change total+charge c hue≤13 ∨ _
  rcases Decidable.em (total+1≤13) with already|already
  · exact Or.inl (by omega)
  · have cut : (List.range 5).all (fun j=>decide (total+charge c j≤13) ||
        (special i s t j || (List.range 5).any (fun d=>!(deleteZero b s t j).contains d)))=true := by
      change (if s<t then if total+1≤13 then true else
        (List.range 5).all (fun j=>decide (total+charge c j≤13) ||
          (special i s t j || (List.range 5).any (fun d=>!(deleteZero b s t j).contains d))) else true)=true at yes
      rw [if_pos order,if_neg already] at yes
      exact yes
    have row:=List.all_eq_true.mp cut hue (List.mem_range.mpr hueBound)
    rcases or_cases row with light|other
    · exact Or.inl (of_decide_eq_true light)
    rcases or_cases other with fixed|missing
    · exact Or.inr fixed
    obtain ⟨d,hd,absent⟩:=List.any_eq_true.mp missing
    have occurs:=List.contains_iff_mem.mpr (live d (List.mem_range.mp hd))
    rw [occurs] at absent
    cases absent
end Erdos132.UncappedPairBound
#print axioms Erdos132.UncappedPairBound.local_alternative
