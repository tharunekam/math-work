import WilsonPositiveType

namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy PositiveKernel
open scoped BigOperators

theorem boundary_weight_positive {X I : Type*} [Fintype I] (g : GaugeGroup)
    (F : I → X → g.image) (β : ℝ) (hβ : 0 ≤ β) :
    Positive (fun x y => ∏ i, Real.exp (-β * action (F i x * (F i y)⁻¹))) := by
  classical
  let D : ℝ := ((g.n+1 : ℕ) : ℝ)
  let v (q : I × Entry g) (x : X) := entry g q.2 (F q.1 x)
  have gd (x y : X) : gram v x y = ∑ i, gram (entry g) (F i x) (F i y) := by
    simp only [gram,v,Fintype.sum_prod_type]
  have eq (x y : X) : (∏ i, Real.exp (-β * action (F i x * (F i y)⁻¹))) =
      Real.exp (∑ _i : I, -β) * Real.exp ((β/D) * gram v x y) := by
    rw [←Real.exp_sum,←Real.exp_add,gd,Finset.mul_sum,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [action,trace_gram]
    change -β *(1-gram (entry g) (F i x) (F i y)/D) =
      -β+β/D * gram (entry g) (F i x) (F i y)
    ring
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have h := scale (exponential_gram v (β/D) (div_nonneg hβ hd)) (Real.exp_pos (∑ _i : I,-β)).le
  simpa only [eq] using h

theorem complex_form_nonnegative {X : Type*} {K : X → X → ℝ} (hK : Positive K)
    (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, (star (c i) * c j) * (K (x i) (x j) : ℂ)).re := by
  have h := add_nonneg (hK n x (fun i => (c i).re)) (hK n x (fun i => (c i).im))
  simpa [Complex.re_sum,Complex.mul_re,Complex.star_def,add_mul,Finset.sum_add_distrib] using h

theorem weighted_boundary_form {X I : Type*} [Fintype I] (g : GaugeGroup)
    (F : I → X → g.image) (β : ℝ) (hβ : 0 ≤ β)
    (n : ℕ) (x : Fin n → X) (amplitude : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, (star (amplitude i) * amplitude j) *
      ((∏ e, Real.exp (-β * action (F e (x i) * (F e (x j))⁻¹))) : ℝ)).re :=
  complex_form_nonnegative (boundary_weight_positive g F β hβ) n x amplitude

end W9061591.WilsonReflection
