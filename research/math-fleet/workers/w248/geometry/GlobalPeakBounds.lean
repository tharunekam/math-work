import Std

namespace CayleyGrowth.GlobalPeakBounds

theorem growth_nine : 13 ^ 9 < 80 * 8 ^ 9 := by decide

theorem exponential_cutoff {k : Nat} (hk : 36 ≤ k) :
    21000 * 80 ^ k < 9 * 100 ^ k := by
  induction hk with
  | refl => decide
  | @step k _ ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      21000 * (80 ^ k * 80) = (21000 * 80 ^ k) * 80 := (Nat.mul_assoc ..).symm
      _ < (9 * 100 ^ k) * 80 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (9 * 100 ^ k) * 100 := Nat.mul_le_mul_left _ (by decide)
      _ = 9 * (100 ^ k * 100) := Nat.mul_assoc ..

/-- The radius lower bound needs only one large sphere and an upper bound on
the early spheres. It applies to every maximizing radius, including ties. -/
theorem all_maxima_after {k peak : Nat} (hk : 36 ≤ k) (f : Nat → Nat)
    (early : ∀ d, d ≤ 9 * k → f d ≤ 21 * 80 ^ k)
    (large : ∃ d, 9 * 100 ^ k ≤ 1000 * f d)
    (maximal : ∀ d, f d ≤ f peak) : 9 * k < peak := by
  apply Nat.lt_of_not_ge
  intro hp
  obtain ⟨d, hd⟩ := large
  have hem := early peak hp
  have hdm := maximal d
  have hcut := exponential_cutoff hk
  omega

theorem radius_gap {k peak : Nat} (hk : 36 ≤ k) (f : Nat → Nat)
    (early : ∀ d, d ≤ 9 * k → f d ≤ 21 * 80 ^ k)
    (large : ∃ d, 9 * 100 ^ k ≤ 1000 * f d)
    (maximal : ∀ d, f d ≤ f peak) : k + 1 ≤ peak - 8 * k := by
  have h := all_maxima_after hk f early large maximal
  omega

end CayleyGrowth.GlobalPeakBounds

#print axioms CayleyGrowth.GlobalPeakBounds.exponential_cutoff
#print axioms CayleyGrowth.GlobalPeakBounds.all_maxima_after
#print axioms CayleyGrowth.GlobalPeakBounds.radius_gap
