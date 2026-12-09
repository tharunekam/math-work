import CycleForcing
import Mathlib.Tactic

namespace LinearForestRigidity

open CycleForcing
variable {K : Type*} [Field K]

def shift (n : Nat) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i.val + 1 = j.val then 1 else 0

theorem path_pivots (n : Nat) (seed : Fin n → Prop)
    (first : ∀ j : Fin n, j.val = 0 → seed j) :
    OrderedPivots (shift (K := K) n) seed := by
  intro j hj
  have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (first j h))
  let i : Fin n := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩
  have next : i.val + 1 = j.val := by
    change j.val - 1 + 1 = j.val
    omega
  have before : i < j := by
    change i.val < j.val
    omega
  refine ⟨i, before, by simp [shift, next], ?_⟩
  intro k hjk _
  have hk : j.val < k.val := hjk
  have hne : i.val + 1 ≠ k.val := by omega
  simp [shift, hne]

/-- Arbitrary changes in upper-triangular entries can be priced by the
number of distinct affected columns outside the initial path seeds. -/
theorem rank_from_path_columns {n : Nat} (M : Matrix (Fin n) (Fin n) K)
    (seed : Fin n → Prop) (first : ∀ j : Fin n, j.val = 0 → seed j) :
    n ≤ M.rank + Nat.card {j : Fin n // seed j ∨
      ∃ i : Fin n, i < j ∧ M i j ≠ shift n i j} := by
  classical
  have bound := rank_with_upper_changes (shift (K := K) n) M seed
    (fun i j => M i j ≠ shift n i j) (path_pivots n seed first)
    (fun _ _ _ h => not_not.mp h)
  simpa only [Fintype.card_fin] using bound

end LinearForestRigidity

#print axioms LinearForestRigidity.path_pivots
#print axioms LinearForestRigidity.rank_from_path_columns
