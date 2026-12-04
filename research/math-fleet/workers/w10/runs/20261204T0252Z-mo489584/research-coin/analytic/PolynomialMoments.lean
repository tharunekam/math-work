import Mathlib

open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

theorem finite_polynomial_moment {ι : Type*} (A : Finset ι) (w z : ι → ℝ)
    (P : Polynomial ℝ) :
    (∑ i ∈ A, w i * P.eval (z i)) =
      ∑ k ∈ P.support, P.coeff k * (∑ i ∈ A, w i * z i ^ k) := by
  classical
  calc
    _ = ∑ i ∈ A, ∑ k ∈ P.support, w i * (P.coeff k * z i ^ k) := by
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    _ = ∑ k ∈ P.support, ∑ i ∈ A, w i * (P.coeff k * z i ^ k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The unit-interval coordinate is exp(-t). Its kth monomial therefore
multiplies the Gamma weight's exponential rate by k+1. -/
theorem reference_monomial_moment {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k) =
      (1 / ((k : ℝ) + 1)) ^ α * Real.Gamma α := by
  have he (t : ℝ) : t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k =
      t ^ (α - 1) * Real.exp (-(((k : ℝ) + 1) * t)) := by
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hα (by positivity)

theorem reference_monomial_integrable {α : ℝ} (hα : 0 < α) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.exp (-t) * Real.exp (-t) ^ k)
      (Set.Ioi 0) := by
  by_contra hn
  have hz := integral_undef hn
  rw [reference_monomial_moment hα k] at hz
  have hpos := mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1)) α)
    (Real.Gamma_pos_of_pos hα)
  exact hpos.ne' hz

/-- A finitely supported polynomial requires only its finitely many scalar
monomial limits. -/
theorem tendsto_finite_polynomial_moment {ι : Type*}
    (A : ℕ → Finset ι) (w z : ℕ → ι → ℝ) (m : ℕ → ℝ) (P : Polynomial ℝ)
    (hm : ∀ k, Tendsto (fun N => ∑ i ∈ A N, w N i * z N i ^ k)
      atTop (𝓝 (m k))) :
    Tendsto (fun N => ∑ i ∈ A N, w N i * P.eval (z N i)) atTop
      (𝓝 (∑ k ∈ P.support, P.coeff k * m k)) := by
  simp_rw [finite_polynomial_moment]
  exact tendsto_finset_sum _ (fun k _ => tendsto_const_nhds.mul (hm k))

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.finite_polynomial_moment
#print axioms OMA.CoinAnalytic489584.reference_monomial_moment
#print axioms OMA.CoinAnalytic489584.reference_monomial_integrable
#print axioms OMA.CoinAnalytic489584.tendsto_finite_polynomial_moment
