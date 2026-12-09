prelude
import Support26407FirstConclusion
import Support26407BranchBoundary
import Support26407BranchDecode

namespace Support26407BranchConclusion
open Force8191Euler Support26407DirectMasks Support26407PackingMass Support26407PackingPhysical
open Support26407BranchPartition Repeated41TailRows
open Support26407BranchRows

/-- The physical 26407 arm has one of these nine named membership masks.
All chain costs, factor support, cutoff tests, and exact numerical shortfalls
are discharged inside the proof. -/
theorem physical_masks (arm : Arm) {V : List Nat} {u v seed : Nat}
    (nd : V.Nodup) (base : anchors arm ⊆ V) (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1) (ha : seed%4=2)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) :
    actual arm V ∈ Support26407PackingRows.candidates arm := by
  have kept := Support26407FirstConclusion.physical_masks arm nd base hu hv ordinary child
    unique seedExclusive ha simple balance
  cases arm with
  | x => exact kept
  | y =>
    have table : (Support26407FirstConclusion.candidates .y).all (fun m => decide
        (m∈Support26407PackingRows.candidates .y ∨ m=23 ∨ m=27)) = true := by decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.mp table _ kept) with h | m
    · exact h
    · exact False.elim (boundary _ m rfl nd base hu hv ordinary child unique seedExclusive ha simple balance)

#print axioms boundary
#print axioms physical_masks
#print axioms decode
#print axioms x_intersections
#print axioms y_intersections
end Support26407BranchConclusion
