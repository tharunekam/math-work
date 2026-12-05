import FlatPivot
import PoolRules
namespace W386Pivot
theorem consequence {b : Nat} {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (W386Sweep.opp j))
    (db : Nat → Nat) (target first : Nat) (ids : List Nat) (word : Nat)
    (admissible : ((first::ids).all (fun j => decide (j<target ∧ db j < 2^b))) = true)
    (same : walk b db word ids (db first) = db target)
    (earlier : ∀ j, j<target → W386Sweep.Holds p (db j)) : W386Sweep.Holds p (db target) := by
  have given (i : Nat) (h : i ∈ first::ids) : holds b p (db i) := by
    obtain ⟨prior,small⟩ := of_decide_eq_true (List.all_eq_true.mp admissible i h)
    obtain ⟨k,bit,yes⟩ := earlier i prior
    have le : k<b := by
      apply Classical.byContradiction
      intro hx
      have hpow := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hx)
      have enough := Nat.ge_two_pow_of_testBit bit
      omega
    exact ⟨k,le,bit,yes⟩
  have done := walk_sound (b := b) (p := p) hop db ids
    (fun i h => given i (by simp [h])) word (db first) (given first (by simp))
  rw [same] at done
  obtain ⟨k,_,bit,yes⟩ := done
  exact ⟨k,bit,yes⟩
end W386Pivot
#print axioms W386Pivot.consequence

