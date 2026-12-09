prelude
import Support26407ZeroExcluded
import Support26407ZeroRows

namespace Support26407ZeroConclusion
open Support26407DirectMasks Support26407PackingRows Support26407PackingPhysical
open Support26407FactorSupport Repeated41TailRows Force8191Euler Support26407PackingMass
open Support26407PackingCosts Support26407ZeroCheck

def candidates : Arm → List Nat
  | .x => [1,10,17,18,20,26]
  | .y => [7,11,13,23,27,29,30,39,43,45,46,51,53,57,60]

/-- The 30 immediate exclusions together with 45 physically priced exclusions
leave six named membership masks on X and fifteen on Y. -/
theorem physical_masks (arm : Arm) {V : List Nat} {u v seed : Nat}
    (nd : V.Nodup) (base : anchors arm ⊆ V) (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1) (ha : seed%4=2)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) : actual arm V ∈ candidates arm := by
  have hp : 0<exceptionalFloor := by decide +kernel
  have pos (p : Nat) (h : p∈V) : 0<p := Nat.lt_trans Nat.zero_lt_one (ordinary p h).1.1
  have direct := (Support26407PhysicalMask.physical_row arm (Nat.lt_of_lt_of_le hp hu)
    (Nat.lt_of_lt_of_le hp hv) V pos base child balance).1
  have partition : (rows arm .remaining).all (fun m => decide
      (m∈candidates arm ∨ m∈Support26407ZeroRows.excluded arm)) = true := by cases arm <;> decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp partition _ direct) with candidate|priced
  · exact candidate
  · rw [← Support26407ZeroRows.labels] at priced
    obtain ⟨r,hr,key⟩ := List.mem_map.mp priced
    exact False.elim (exclude_row arm r (Support26407ZeroRows.checked arm r hr) nd base key hu hv ordinary
      child unique seedExclusive ha simple balance)

#print axioms physical_masks
end Support26407ZeroConclusion
