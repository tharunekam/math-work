prelude
import Support26407FirstExcluded
import Support26407ZeroConclusion

namespace Support26407FirstConclusion
open Support26407DirectMasks Support26407PackingRows Support26407PackingPhysical
open Support26407FactorSupport Repeated41TailRows Force8191Euler Support26407PackingMass
open Support26407PackingCosts Support26407ZeroCheck

def candidates : Arm → List Nat
  | .x => [1,10,17,26]
  | .y => [23,27,29,30,39,43,45]

/-- Combining the thirty direct, forty-five unrestricted, and ten first-edge
exclusions leaves four named membership masks on X and seven on Y. -/
theorem physical_masks (arm : Arm) {V : List Nat} {u v seed : Nat}
    (nd : V.Nodup) (base : anchors arm ⊆ V) (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1) (ha : seed%4=2)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) : actual arm V ∈ candidates arm := by
  have earlier := Support26407ZeroConclusion.physical_masks arm nd base hu hv ordinary child unique
    seedExclusive ha simple balance
  have partition : (Support26407ZeroConclusion.candidates arm).all (fun m => decide
      (m∈candidates arm ∨ m∈Support26407FirstRows.excluded arm)) = true := by cases arm <;> decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp partition _ earlier) with candidate|priced
  · exact candidate
  · rw [← Support26407FirstRows.labels] at priced
    obtain ⟨r,hr,key⟩ := List.mem_map.mp priced
    exact False.elim (exclude_row arm r (Support26407FirstRows.checked arm r hr) nd base key hu hv ordinary
      child unique seedExclusive ha simple balance)

#print axioms exclude_row
#print axioms physical_masks
end Support26407FirstConclusion
