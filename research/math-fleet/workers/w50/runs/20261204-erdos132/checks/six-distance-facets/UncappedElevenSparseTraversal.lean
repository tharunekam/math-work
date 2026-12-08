import UncappedElevenTraversal

namespace Erdos132.UncappedEleven.SparseTraversal
open Erdos132.SixPinClique
abbrev Row := List (Nat × Nat)

def valid (b : Bank) (u : Nat) (row : Row) : Bool :=
  b.pairs.all fun e=>decide (e.first≠u) || row.contains (e.second,e.hue)

def entries (r : Row) (s : Nat) : List Nat :=
  (r.filter fun e=>e.1==s).map Prod.snd

theorem covered {b : Bank} {u : Nat} {r : Row} (ok : valid b u r=true)
    {s c : Nat} (hc : c∈colors b u s) : c∈entries r s := by
  obtain ⟨e,he,eq⟩:=List.mem_map.mp hc
  obtain ⟨inside,cmp⟩:=List.mem_filter.mp he
  obtain ⟨first,last⟩:=of_decide_eq_true cmp
  have seen:=List.all_eq_true.mp ok e inside
  have member : (s,c)∈r := List.contains_iff_mem.mp (by simpa [first,last,eq] using seen)
  exact List.mem_map.mpr ⟨(s,c),List.mem_filter.mpr ⟨member,by simp⟩,rfl⟩

inductive Rows (b : Bank) : List Nat → List Row → Prop
  | nil : Rows b [] []
  | cons {u : Nat} {r : Row} {us rs} (ok : valid b u r=true) (tail : Rows b us rs) :
      Rows b (u::us) (r::rs)

def alternatives (s : Nat) : List Row → List (List Nat)
  | [] => [[]]
  | row::rows => (entries row s).flatMap fun c=>(alternatives s rows).map (List.cons c)

theorem assign_complete (b : Bank) (s : Nat) {us rs} (cover : Rows b us rs)
    {cs : List Nat} (fits : cs∈assignments b s us) : cs∈alternatives s rs := by
  induction cover generalizing cs with
  | nil => exact fits
  | cons ok tail ih =>
    obtain ⟨c,hc,part⟩:=List.mem_flatMap.mp fits
    obtain ⟨rest,existsRest,rfl⟩:=List.mem_map.mp part
    exact List.mem_flatMap.mpr ⟨c,covered ok hc,List.mem_map.mpr ⟨rest,ih existsRest,rfl⟩⟩

def quick (b : Bank) (p : State) (rows : List Row) : List State :=
  (b.stars.filter fun s=>p.stars.all (fun old=>decide (old<s))).flatMap fun s=>
    (alternatives s rows).map (fun cs=>extend p s cs)

theorem includes {b : Bank} {p : State} {rows : List Row} (cover : Rows b p.stars rows)
    {q : State} (child : q∈successors b p) : q∈quick b p rows := by
  obtain ⟨s,sorted,generated⟩:=List.mem_flatMap.mp child
  obtain ⟨cs,fitted,rfl⟩:=List.mem_map.mp generated
  exact List.mem_flatMap.mpr ⟨s,sorted,List.mem_map.mpr ⟨cs,assign_complete b s cover fitted,rfl⟩⟩

theorem quick_safe {b : Bank} {p : State} {rows : List Row} {n : Nat}
    (cover : Rows b p.stars rows) (every : ∀q∈quick b p rows,safe b q n) : safe b p (n+1) :=
  fun q h=>every q (includes cover h)
end Erdos132.UncappedEleven.SparseTraversal
#print axioms Erdos132.UncappedEleven.SparseTraversal.quick_safe
