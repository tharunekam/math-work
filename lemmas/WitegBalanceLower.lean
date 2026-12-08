module
prelude
public import WitegBalance

public section
namespace WitegBalance
open WitegForest

private theorem donor_products (ps : List Nat) (pos : ∀ p ∈ ps, 0 < p) :
    0 < ps.prod ∧ ps.prod ≤ (ps.map Nat.succ).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨positive,le⟩ := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
    exact ⟨Nat.mul_pos (pos p (by simp)) positive, Nat.mul_le_mul (Nat.le_succ p) le⟩

/-- If the true repeated-prime multiplier is greater than one, the exact
processed ratio strictly undershoots the target at every feasible node. -/
theorem below_target {r : Fraction} {pending : List Nat} {m d a b : Nat}
    (h : Balanced r pending m d a b) (strict : d < m) (ha : 0 < a) :
    r.lt (⟨a,b⟩ : Fraction) = true := by
  have t : Fraction.Represents (⟨a,b⟩ : Fraction) a b :=
    ⟨h.targetDenominator,h.targetDenominator,rfl⟩
  apply (Fraction.lt_iff h.ratio t).mpr
  obtain ⟨positive,le⟩ := donor_products pending h.positive
  have order := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right strict positive) (Nat.mul_le_mul_left m le)
  calc
    _ = a*(d*pending.prod)*b := by ac_rfl
    _ < a*(m*(pending.map Nat.succ).prod)*b :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left order ha) h.targetDenominator
    _ = _ := by ac_rfl

/-- The true product of the binary and two repeated-prime multipliers always
exceeds one for the positive prime powers in the registered equation. -/
theorem kernel_strict {u v w : Nat} (hv : 0 < v) (hw : 0 < w) :
    u*v*w < (u+1)*(v+1)*(w+1) := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self u) hv) hw
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul (Nat.mul_le_mul_left (u+1) (Nat.le_succ v)) (Nat.le_succ w))

#print axioms below_target
#print axioms kernel_strict
end WitegBalance
