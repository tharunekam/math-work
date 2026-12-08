import HeightScheduleBarrier

namespace DenseSidon.MixedRadix.HeightSchedule

/-- The next-stage envelope for one binary carry bit per coordinate. -/
theorem one_bit_barrier (v : ℕ → ℝ) (nonneg : ∀ k, 0 ≤ v k)
    {a : ℝ} (positive : 0 ≤ a) (small : a < 2 * Real.sqrt 2) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ a * Real.sqrt (v k) < v (k+1) - v k + (k:ℝ) := by
  have rt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have square : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have scaled : a * Real.sqrt 2 < 4 := calc
    _ < (2 * Real.sqrt 2) * Real.sqrt 2 := mul_lt_mul_of_pos_right small rt
    _ = 4 := by nlinarith only [square]
  obtain ⟨k,hk,h⟩ := coefficient_barrier (fun k => 2 * v k)
    (fun k => mul_nonneg (by norm_num) (nonneg k))
    (mul_nonneg positive rt.le) scaled N
  change (a * Real.sqrt 2) * Real.sqrt (2 * v k) <
    2 * v (k+1) - 2 * v k + 2 * (k:ℝ) at h
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  have reduce : (a * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (v k)) =
      2 * (a * Real.sqrt (v k)) := calc
    _ = a * (Real.sqrt 2)^2 * Real.sqrt (v k) := by ring
    _ = _ := by rw [square]; ring
  rw [reduce] at h
  exact ⟨k,hk,by linarith only [h]⟩

end DenseSidon.MixedRadix.HeightSchedule

#print axioms DenseSidon.MixedRadix.HeightSchedule.one_bit_barrier
