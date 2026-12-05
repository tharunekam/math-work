import OMAReductions.R_Rule30_centerColumn_frequency_half_R1
import TemporalWindows

namespace Rule30Temporal
open Finset

def column (t : ℕ) : ℤ := if Rule30.centerColumn t then 1 else -1

theorem column_unit (t : ℕ) : |column t| ≤ 1 := by
  unfold column
  cases Rule30.centerColumn t <;> decide

/-- A finite test on genuine temporal correlations of the single-seed central column. -/
theorem finite_discrepancy {n h k : ℕ} (positive : 0<h)
    (boundary : 4*(k:ℤ)*h ≤ n)
    (correlations : (2*(k:ℤ))^2*pairSum column n h ≤ (h:ℤ)^2*n) :
    (k:ℤ) * |shift column n 0| ≤ n := by
  let W := windowSum column n h
  let D := shift column n 0
  have cs : W^2 ≤ (n:ℤ)*pairSum column n h := window_cauchy column n h
  have sq : ((2*(k:ℤ))*|W|)^2 ≤ ((h:ℤ)*n)^2 := by
    calc
      _ = (2*(k:ℤ))^2*W^2 := by rw [mul_pow,sq_abs]
      _ ≤ (2*(k:ℤ))^2*((n:ℤ)*pairSum column n h) := mul_le_mul_of_nonneg_left cs (sq_nonneg _)
      _ = (n:ℤ)*((2*(k:ℤ))^2*pairSum column n h) := by ring
      _ ≤ (n:ℤ)*((h:ℤ)^2*n) := mul_le_mul_of_nonneg_left correlations (by positivity)
      _ = _ := by ring
  have first : (2*(k:ℤ))*|W| ≤ (h:ℤ)*n := (sq_le_sq₀ (by positivity) (by positivity)).mp sq
  have bnd : |W-(h:ℤ)*D| ≤ 2*(h:ℤ)*h := window_boundary column column_unit n h
  have tr : (h:ℤ)*|D| ≤ |W| + 2*(h:ℤ)*h := by
    calc
      _ = |(h:ℤ)*D| := by rw [abs_mul,abs_of_nonneg (show 0≤(h:ℤ) by positivity)]
      _ = |W + - (W-(h:ℤ)*D)| := by congr 1; ring
      _ ≤ |W| + |-(W-(h:ℤ)*D)| := abs_add_le ..
      _ ≤ _ := by rw [abs_neg]; omega
  have twice := mul_le_mul_of_nonneg_left tr (show 0≤2*(k:ℤ) by positivity)
  have edge := mul_le_mul_of_nonneg_right boundary (show 0≤(h:ℤ) by positivity)
  have combined : (h:ℤ)*((k:ℤ)*|D|) ≤ (h:ℤ)*n := by nlinarith only [twice,first,edge]
  exact (mul_le_mul_left (show 0<(h:ℤ) by exact_mod_cast positive)).mp combined

/-- Uniform finite correlation bounds imply exactly the registered integer discrepancy target. -/
theorem registered_of_temporal (small : ∀ k : ℕ, 1≤k → ∃ h : ℕ, 0<h ∧
    ∃ m : ℕ, ∀ n : ℕ, m≤n → (2*(k:ℤ))^2*pairSum column n h ≤ (h:ℤ)^2*n) :
    OMA.R_Rule30_centerColumn_frequency_half_R1.H2 := by
  intro k hk
  obtain ⟨h,positive,m,smallN⟩ := small k hk
  refine ⟨max m (4*k*h),?_⟩
  intro n hn
  have hm : m≤n := le_trans (le_max_left ..) hn
  have edge : 4*k*h≤n := le_trans (le_max_right ..) hn
  have bound := finite_discrepancy positive (by exact_mod_cast edge) (smallN n hm)
  simpa [shift,column] using bound

end Rule30Temporal

#print axioms Rule30Temporal.column_unit
#print axioms Rule30Temporal.finite_discrepancy
#print axioms Rule30Temporal.registered_of_temporal
