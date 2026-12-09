module
prelude
public import Repeated41SectorCount
import Init.Data.List.Find
import Init.RCases

@[expose] public section
namespace Repeated41SectorCount
open Repeated41ForestSplit

/-- Label a binary root by the selected factor containing it. -/
def rootLabel (ids : List Nat) (seeds : Nat → List Nat) (q : Nat) : Option Nat :=
  ids.find? (fun i => decide (q ∈ seeds i))

theorem rootLabel_iff {ids : List Nat} {seeds : Nat → List Nat}
    (apart : ∀ i ∈ ids, ∀ j ∈ ids, ∀ q ∈ seeds i, q ∈ seeds j → i=j)
    {i q : Nat} : rootLabel ids seeds q = some i ↔ i ∈ ids ∧ q ∈ seeds i := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p := fun t => decide (q ∈ seeds t)) h)⟩
  · rintro ⟨hi,hq⟩
    cases h : rootLabel ids seeds q with
    | none =>
      have absent := List.find?_eq_none.mp h i hi
      exact False.elim (absent (decide_eq_true hq))
    | some j =>
      have hj := List.mem_of_find?_eq_some h
      have qj := of_decide_eq_true (List.find?_some (p := fun t => decide (q ∈ seeds t)) h)
      exact congrArg some (apart j hj i hi q qj hq)

/-- The counted labels are actual forests rooted at the chosen factors.
Distinct nonempty binary seed lists yield disjoint nonempty descendant
forests. Removing 5 from the lists derives the stripped-root condition. -/
theorem rooted_counts {P rootsB rootsR : List Nat} {children : Nat → List Nat}
    (nd : P.Nodup) (cover : P.Perm ((rootsB++rootsR)++P.flatMap children))
    (five : 5 ∈ rootsB) (known : ∀ p ∈ core10, p ∈ P)
    (coreChild : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → q ∈ children p)
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q < p)
    (rs : List Nat) (distinct : rs.Nodup) (seeds : Nat → List Nat)
    (inBinary : ∀ i ∈ allIds rs, ∀ q ∈ seeds i, q ∈ rootsB)
    (inhabited : ∀ i ∈ allIds rs, ∃ q, q ∈ seeds i)
    (apart : ∀ i ∈ allIds rs, ∀ j ∈ allIds rs, ∀ q ∈ seeds i, q ∈ seeds j → i=j)
    (strip : ∀ i ∈ allIds rs, 5 ∉ seeds i) :
    ∃ source : Nat → Supplier,
      (∀ q ∈ rootsB, source q = .binary) ∧ (∀ q ∈ rootsR, source q = .repeated) ∧
      (∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p) ∧
      let tag := owner P.sum source (rootLabel (allIds rs) seeds)
      (∀ i ∈ allIds rs, ∀ q ∈ seeds i, tag q = some i) ∧
      (∀ i ∈ allIds rs, ∃ q ∈ rootsB, tag q = some i) ∧
      ((allIds rs).filter (touches tag)).length ≤ 4 ∧
      2*rs.length-4 ≤ ((allIds rs).filter (fun i => !(touches tag i))).length ∧
      rs.length-4 ≤ ((noFiveIds rs).filter (fun i => !(touches tag i))).length := by
  have no5 : rootLabel (allIds rs) seeds 5 = none := List.find?_eq_none.mpr (by
    intro i hi present
    exact strip i hi (of_decide_eq_true present))
  obtain ⟨src,binary,repeated,ordinary,counts⟩ :=
    cover_counts nd cover five known coreChild decreases rs distinct _ no5
  have root (i) (hi : i ∈ allIds rs) (q) (hq : q ∈ seeds i) :
      owner P.sum src (rootLabel (allIds rs) seeds) q = some i := by
    rw [owner,binary q (inBinary i hi q hq)]
    exact (rootLabel_iff apart).mpr ⟨hi,hq⟩
  refine ⟨src,binary,repeated,ordinary,root,?_,counts⟩
  intro i hi
  obtain ⟨q,hq⟩ := inhabited i hi
  exact ⟨q,inBinary i hi q hq,root i hi q hq⟩

end Repeated41SectorCount
#print axioms Repeated41SectorCount.rooted_counts
