import QueueLongDimensionPolynomial
import QueuePhysicalDeathPolynomial
import QueueDimensionTranspose

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace WastlundQueueLongDimension
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueuePhysicalCenteredBounds
open WastlundQueueEnergyRadius WastlundQueueMomentUnits
open WastlundGhostPhysicalTriangle

/-- Whole-disk theorem on a sorted board with an explicit, all-rank height. -/
theorem sorted {m n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hsort : n ≤ m)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n z ≠ 0 := by
  have hm := (WastlundQueueDimensionTerminal.thickness hk hsize).1
  exact (WastlundQueuePhysicalDeathPolynomial.nonzero_iff hk hm hn z hz).mpr
    (WastlundQueueLongDimensionPolynomial.sorted hk hn hsort hsize z hz)

/-- The matching integral throughout its conjectured disk, for either
dimension at least 18000 times k times the square root of k. -/
theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ (max m n:ℕ))
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) : registeredIntegralValue k m n z ≠ 0 := by
  rcases le_total n m with h | h
  · rw [max_eq_left h] at hsize
    exact sorted hk hn h hsize z hz
  · rw [max_eq_right h] at hsize
    rw [WastlundQueueDimensionTranspose.integral_transpose k m n z]
    exact sorted hk hm h hsize z (by simpa only [mul_comm (n:ℝ)] using hz)


theorem integral_nat {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hd : 324000000*k^3 ≤ (max m n)^2) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n z ≠ 0 := by
  apply integral hk hm hn _ z hz
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  have hcast : (324000000:ℝ)*(k:ℝ)^3 ≤ ((max m n:ℕ):ℝ)^2 := by exact_mod_cast hd
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
  nlinarith only [hcast]

/-- For each fixed matching rank the unrestricted conjecture is equivalent
to an explicitly finite collection of sorted natural board dimensions. -/
theorem finite_remainder {k : ℕ} (hk : 2 ≤ k) :
    (∀ m n : ℕ, k ≤ m → k ≤ n → ∀ z : ℂ, ‖z‖ < ((m:ℝ)*n)/k →
      registeredIntegralValue k m n z ≠ 0) ↔
    (∀ m n : ℕ, k ≤ n → n ≤ m → m^2 < 324000000*k^3 →
      ∀ z : ℂ, ‖z‖ < ((m:ℝ)*n)/k → registeredIntegralValue k m n z ≠ 0) := by
  constructor
  · exact fun H m n hn hnm _ => H m n (hn.trans hnm) hn
  · intro H m n hm hn z hz
    by_cases h : 324000000*k^3 ≤ (max m n)^2
    · exact integral_nat hk hm hn h z hz
    · rcases le_total n m with hnm | hmn
      · rw [max_eq_left hnm] at h
        exact H m n hn hnm (lt_of_not_ge h) z hz
      · rw [max_eq_right hmn] at h
        rw [WastlundQueueDimensionTranspose.integral_transpose k m n z]
        exact H n m hm hmn (lt_of_not_ge h) z (by simpa only [mul_comm (m:ℝ) (n:ℝ)] using hz)

/-- The conclusion expressed directly as the catalog's Lebesgue integral. -/
theorem literal_integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hd : 324000000*k^3 ≤ (max m n)^2) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (∫ a : Fin m → Fin n → ℝ in {a | ∀ i j, 0 ≤ a i j},
      Complex.exp (z * Complex.ofReal (sInf {v : ℝ | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
        v = ∑ i, a (row i) (col i)}) - ((∑ i, ∑ j, a i j : ℝ) : ℂ))) ≠ 0 :=
  integral_nat hk hm hn hd z hz

end WastlundQueueLongDimension
