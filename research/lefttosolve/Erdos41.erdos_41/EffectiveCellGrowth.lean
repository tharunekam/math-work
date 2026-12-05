module
prelude
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.EffectiveCellGrowth

private theorem next_growth (e : Nat → Nat) (k : Nat)
    (prior : 101^k*e 0≤100^k*e k) (step : 101*e k<100*e (k+1)) :
    101^(k+1)*e 0<100^(k+1)*e (k+1) := by
  calc
    101^(k+1)*e 0 = 101*(101^k*e 0) := by simp [Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ 101*(100^k*e k) := Nat.mul_le_mul_left _ prior
    _ = 100^k*(101*e k) := by simp [Nat.mul_left_comm]
    _ < 100^k*(100*e (k+1)) := Nat.mul_lt_mul_of_pos_left step (Nat.pow_pos (by decide : 0<100))
    _ = 100^(k+1)*e (k+1) := by simp [Nat.pow_succ,Nat.mul_assoc]

/-- If aggregate energy cannot grow geometrically for all J+1 refinements,
some actual refinement has relative increase at most one percent. -/
theorem clean_growth (e : Nat → Nat) (J : Nat)
    (ceiling : 100^(J+1)*e (J+1)≤101^(J+1)*e 0) :
    ∃j, j≤J ∧ 100*e (j+1)≤101*e j := by
  rcases Classical.em (∃j, j≤J ∧ 100*e (j+1)≤101*e j) with found|none
  · exact found
  · have gain (k : Nat) (hk : k≤J) : 101*e k<100*e (k+1) := by
      rcases Nat.lt_or_ge (101*e k) (100*e (k+1)) with h|h
      · exact h
      · exact False.elim (none ⟨k,hk,h⟩)
    have walk (k : Nat) (hk : k≤J) : 101^k*e 0≤100^k*e k := by
      induction k with
      | zero => simp
      | succ k ih => exact Nat.le_of_lt (next_growth e k (ih (Nat.le_of_succ_le hk)) (gain k (Nat.le_of_succ_le hk)))
    have impossible := next_growth e J (walk J (Nat.le_refl _)) (gain J (Nat.le_refl _))
    exact False.elim ((Nat.not_lt_of_ge ceiling) impossible)

end Erdos41.EffectiveCellGrowth
#print axioms Erdos41.EffectiveCellGrowth.clean_growth
