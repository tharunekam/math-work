import Composition

namespace Mordell82

private theorem square_residue_four :
    ∀ a b : ZMod 4, a ^ 2 = b ^ 3 + 82 → b = 3 := by decide

/-- All integral points, given the obstruction on the nonnegative quadrant. -/
theorem integer_points_of_natural
    (natural : ∀ x y : ℕ, x ^ 2 = y ^ 3 + 82 → False) (x y : ℤ) :
    x ^ 2 = y ^ 3 + 82 ↔ y = -1 ∧ (x = 9 ∨ x = -9) := by
  constructor
  · intro h
    by_cases hy : 0 ≤ y
    · have hc : (x.natAbs : ℤ) ^ 2 = (y.toNat : ℤ) ^ 3 + 82 := by
        simpa only [Int.natCast_natAbs, sq_abs, Int.toNat_of_nonneg hy] using h
      exact (natural x.natAbs y.toNat (by exact_mod_cast hc)).elim
    · have lower : -4 ≤ y := by
        by_contra! low
        have hy5 : y + 5 ≤ 0 := by omega
        have hf : 0 ≤ y ^ 2 - 5*y + 25 := by nlinarith only [sq_nonneg y, hy5]
        nlinarith only [h, sq_nonneg x, mul_nonpos_of_nonpos_of_nonneg hy5 hf]
      have hm : (x : ZMod 4) ^ 2 = (y : ZMod 4) ^ 3 + 82 := by
        simpa only [Int.cast_pow, Int.cast_add, Int.cast_ofNat] using
          congrArg (fun n : ℤ => (n : ZMod 4)) h
      have residue := square_residue_four _ _ hm
      have upper : y ≤ -1 := by omega
      have hy1 : y = -1 := by interval_cases y <;> norm_num at residue ⊢
      subst y
      have hprod : (x - 9) * (x + 9) = 0 := by nlinarith only [h]
      refine ⟨rfl, ?_⟩
      rcases mul_eq_zero.mp hprod with hp | hp <;> omega
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

theorem integer_points (x y : ℤ) :
    x ^ 2 = y ^ 3 + 82 ↔ y = -1 ∧ (x = 9 ∨ x = -9) :=
  integer_points_of_natural OMA.solution x y

end Mordell82

#print axioms Mordell82.integer_points_of_natural
#print axioms Mordell82.integer_points
