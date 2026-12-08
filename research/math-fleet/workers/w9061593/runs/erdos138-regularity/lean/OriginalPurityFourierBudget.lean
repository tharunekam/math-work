import Mathlib

namespace E138Regularity.PhysicalProbeSampling

/-- Relativized graph purity is strong enough for an absolute Fourier
threshold at every individual row's own mean. -/
theorem original_purity_pays_for_observable_spectrum {r u a ε : ℝ}
    (rp : 0 < r) (ru : r ≤ u) (u1 : u ≤ 1) (au : a ≤ u) (ep : 0 ≤ ε)
    (tiny : 1024*ε ≤ r^8) (loss : u-a ≤ 8*ε*u) :
    0 < a ∧ a ≤ 1 ∧ r/2 ≤ a ∧ u-a ≤ a^2/32 := by
  have up := rp.trans_le ru
  have one : r^8 ≤ 1 := pow_le_one₀ rp.le (ru.trans u1)
  have small : 8*ε ≤ 1/2 := by linarith
  have half : u/2 ≤ a := by nlinarith only [loss,mul_le_mul_of_nonneg_right small up.le]
  have r8 : r^8 ≤ u^2 := (pow_le_pow_left₀ rp.le ru 8).trans
    (pow_le_pow_of_le_one up.le u1 (by decide : (2:ℕ) ≤ 8))
  have basic : 8*ε ≤ u^2/128 := by linarith
  have second : u^2/128 ≤ a^2/32 := by
    have p := pow_le_pow_left₀ (by linarith only [up] : 0 ≤ u/2) half 2
    nlinarith only [p]
  refine ⟨(half_pos up).trans_le half,au.trans u1,by linarith,?_⟩
  have weighted : 8*ε*u ≤ 8*ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left u1 (mul_nonneg (by norm_num : (0:ℝ)≤8) ep)
  exact loss.trans (weighted.trans (basic.trans second))

end E138Regularity.PhysicalProbeSampling
