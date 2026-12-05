import QueueOccupationRegular
import QueueOccupationTriangle

noncomputable section

open Filter
open scoped Topology

namespace WastlundQueueOccupationExactMean

open WastlundQueueOccupationRow WastlundQueueOccupationNormalization
  WastlundQueueOccupationTriangle WastlundQueueOccupationRegular

/-- Sum of the reciprocal row rates up through stage `i`. -/
def rowMean (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => rowMean m i + 1 / ((m - (i + 1) + 1 : ℕ) : ℝ)

/-- Triangular mean in the original, unscaled cost variable. -/
def costMean (m n k : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => costMean m n k i + rowMean m (i + 1) / ((n - k + (i + 1) : ℕ) : ℝ)

/-- At zero tilt the total mass is one, and the first occupation level is the
partial sum of reciprocal row rates. -/
theorem occupation_zero_values {m n k i : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i ≤ k) :
    F m n k 0 i 0 = 1 ∧ F m n k 0 i 1 = (rowMean m i : ℂ) := by
  have hm0 : 0 < m := lt_of_lt_of_le hk hm
  have hn0 : 0 < n := lt_of_lt_of_le hk hn
  have hz : ‖(0 : ℂ)‖ < ((m : ℝ) * n) / k := by rw [norm_zero]; positivity
  induction i with
  | zero =>
    refine ⟨base m n k 0, ?_⟩
    simpa [rowMean] using beyond m n k 0 0 1 (by decide)
  | succ i ih =>
    obtain ⟨hMass, hFirst⟩ := ih (by omega)
    refine ⟨?_, ?_⟩
    · simpa [mixed, price, hMass] using emptyLevel m n k 0 i hk hm hn hi hz
    · have hRate : ((m - (i + 1) + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (show m - (i + 1) + 1 ≠ 0 by omega)
      have hBalance :
          ((m - (i + 1) + 1 : ℕ) : ℂ) * F m n k 0 (i + 1) 1 =
            1 + ((m - (i + 1) + 1 : ℕ) : ℂ) * (rowMean m i : ℂ) := by
        simpa [mixed, price, hMass, hFirst] using rateBalance m n k 0 i 0 hk hm hn hi hz
      apply mul_left_cancel₀ hRate
      rw [hBalance]
      simp only [rowMean, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast]
      field_simp [hRate] <;> ring

/-- Differentiating the mass balance at zero gives the triangular cost mean.
The factor of the tilt annihilates the derivative of the first occupation level. -/
theorem endpoint_hasDerivAt {m n k i : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i ≤ k) :
    HasDerivAt (fun z : ℂ => F m n k z i 0) (costMean m n k i : ℂ) 0 := by
  have hm0 : 0 < m := lt_of_lt_of_le hk hm
  have hn0 : 0 < n := lt_of_lt_of_le hk hn
  have hradius : (0 : ℝ) < ((m : ℝ) * n) / k := by positivity
  have hBall : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ((m : ℝ) * n) / k := by
    change {z : ℂ | ‖z‖ < ((m : ℝ) * n) / k} ∈ 𝓝 (0 : ℂ)
    simpa [Metric.ball] using Metric.ball_mem_nhds (0 : ℂ) hradius
  induction i with
  | zero =>
    simpa only [base, costMean, Complex.ofReal_zero] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | succ i ih =>
    have hPrev := ih (by omega)
    let D : ℂ := ((n - k + (i + 1) : ℕ) : ℂ)
    have hLocal : (fun z : ℂ => F m n k z (i + 1) 0) =ᶠ[𝓝 0]
        (fun z => F m n k z i 0 + (z / D) * F m n k z (i + 1) 1) := by
      filter_upwards [hBall] with z hz
      simpa [mixed, price, D] using emptyLevel m n k z i hk hm hn hi hz
    have hProduct := ((hasDerivAt_id' (0 : ℂ)).div_const D).mul
      (differentiable_F m n k (i + 1) 1).hasDerivAt
    have hSum := hPrev.add hProduct
    apply (differentiable_F m n k (i + 1) 0).hasDerivAt.congr_deriv
    rw [hLocal.deriv_eq]
    refine hSum.deriv.trans ?_
    have hFirst := (occupation_zero_values hk hm hn hi).2
    simp only [hFirst, zero_div, zero_mul, add_zero, costMean, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_natCast, D]
    ring

theorem endpoint_deriv {m n k i : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i ≤ k) :
    deriv (fun z : ℂ => F m n k z i 0) 0 = (costMean m n k i : ℂ) :=
  (endpoint_hasDerivAt hk hm hn hi).deriv

end WastlundQueueOccupationExactMean
