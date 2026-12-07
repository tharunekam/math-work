import WilsonExponentialGram
import WilsonPartitionLower

namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy PositiveKernel
open scoped BigOperators Matrix

abbrev Entry (g : GaugeGroup) := Fin (g.n+1) × Fin (g.n+1) × Bool

noncomputable def entry (g : GaugeGroup) (e : Entry g) (a : g.image) : ℝ :=
  if e.2.2 then (a.val.val e.1 e.2.1).re else (a.val.val e.1 e.2.1).im

theorem trace_gram (g : GaugeGroup) (a b : g.image) :
    (a*b⁻¹).val.val.trace.re = gram (entry g) a b := by
  classical
  change (a.val.val * b.val.valᴴ).trace.re = _
  simp [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_re,
    gram,entry,Fintype.sum_prod_type,Fintype.sum_bool,Complex.re_sum,Finset.sum_add_distrib]

theorem weight_positive (g : GaugeGroup) (β : ℝ) (hβ : 0 ≤ β) :
    Positive (fun a b : g.image => Real.exp (-β * action (a*b⁻¹))) := by
  let D : ℝ := ((g.n+1 : ℕ) : ℝ)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have h := scale (exponential_gram (entry g) (β/D) (div_nonneg hβ hd)) (Real.exp_pos (-β)).le
  have expand (a b : g.image) : Real.exp (-β * action (a*b⁻¹)) =
      Real.exp (-β) * Real.exp (β/D * gram (entry g) a b) := by
    rw [←Real.exp_add, action, trace_gram]
    congr 1
    change -β * (1 - gram (entry g) a b / D) = -β + β / D * gram (entry g) a b
    ring
  simpa only [expand] using h

end W9061591.WilsonReflection
