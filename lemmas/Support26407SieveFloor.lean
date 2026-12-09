prelude
import Support26407SieveBox

namespace Support26407SieveFloor
open Force8191Euler Support26407DirectMasks Support26407PackingRows Support26407PackingPhysical
open Support26407SieveBox

def eulerFloor (K : List Nat) := eulerNum K / (2*K.prod-eulerNum K)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every row left by the direct Euler/supplier tests already enforces the
18128 cutoff by its own Euler quotient. -/
theorem floor_dominates (a : Arm) {m : Nat} (row : m ∈ rows a .remaining) :
    18128 ≤ eulerFloor (core a m) := by
  have check : (rows a .remaining).all (fun m => decide (18128 ≤ eulerFloor (core a m))) = true := by
    cases a <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check m row)

theorem actual_large (a : Arm) {V : List Nat} (base : anchors a ⊆ V)
    {u v : Nat} (hu : 0<u) (hv : 0<v) (pos : ∀ p∈V, 0<p)
    (child : ∀ p∈V, ∀ t, Repeated41TailRows.PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) {q : Nat}
    (hq : q∈remainder V (core a (actual a V))) : minPrime (core a (actual a V)) < q := by
  obtain ⟨nk,inc⟩ := actual_fields a V base
  have row := (Support26407PhysicalMask.physical_row a hu hv V pos base child balance).1
  have bound := Support26407PackingFloor.outside_gt_floor hu hv V _ _ pos (split V _ nk inc) hq balance
  unfold minPrime
  exact Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (floor_dominates a row) bound,bound⟩

#print axioms floor_dominates
#print axioms actual_large
end Support26407SieveFloor
