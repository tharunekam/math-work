import Mathlib
import DegreeOneTransport

open scoped NumberField Topology
open Filter
namespace W39.DegreeOne
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- A uniform bound on all Euler products would follow from convergence of the
reciprocal norms. This finite-product comparison needs no Euler-product identity. -/
theorem euler_products_bounded
    (h : Summable (fun I : PrimeIdeal K => 1/(I.val.absNorm : ℝ))) :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      ‖∏' I : PrimeIdeal K, (1-(I.val.absNorm : ℂ)^(-(s : ℂ)))⁻¹‖ ≤ C := by
  classical
  let u (I : PrimeIdeal K) : ℝ := 1/(I.val.absNorm : ℝ)
  have hu (I : PrimeIdeal K) : 0 ≤ u I := by dsimp [u]; positivity
  have hsum : Summable (fun I => 2*u I) := h.mul_left 2
  let B := ∑' I : PrimeIdeal K, 2*u I
  refine ⟨Real.exp B, fun s hs => ?_⟩
  let term (I : PrimeIdeal K) := (1-(I.val.absNorm : ℂ)^(-(s : ℂ)))⁻¹
  have localBound (I : PrimeIdeal K) : ‖term I‖ ≤ Real.exp (2*u I) := by
    have hN0 : I.val.absNorm ≠ 0 := fun e => I.prop.2 (Ideal.absNorm_eq_zero_iff.mp e)
    have hN1 : I.val.absNorm ≠ 1 := fun e => I.prop.1.ne_top (Ideal.absNorm_eq_one_iff.mp e)
    have hN2 : (2 : ℝ) ≤ I.val.absNorm := by exact_mod_cast (show 2 ≤ I.val.absNorm by omega)
    have hhalf : u I ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hN2
    let z := (I.val.absNorm : ℂ)^(-(s : ℂ))
    have hz : ‖z‖ ≤ u I := by
      dsimp [z,u]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hN0), Complex.neg_re,
        Complex.ofReal_re, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hx : 0 < 1-u I := by linarith
    have hd : 1-u I ≤ ‖(1:ℂ)-z‖ := by
      have hh := norm_sub_norm_le (1:ℂ) z
      rw [norm_one] at hh
      linarith
    change ‖((1:ℂ)-z)⁻¹‖ ≤ _
    rw [norm_inv]
    calc
      _ ≤ 1/(1-u I) := by simpa [one_div] using one_div_le_one_div_of_le hx hd
      _ ≤ 1 + 2*u I := (div_le_iff₀ hx).mpr (by
        nlinarith [mul_nonneg (hu I) (show 0 ≤ 1-2*u I by linarith)])
      _ ≤ _ := by linarith [Real.add_one_le_exp (2*u I)]
  have hpartial (T : Finset (PrimeIdeal K)) : ‖∏ I ∈ T, term I‖ ≤ Real.exp B := by
    have pf : ‖∏ I ∈ T, term I‖ ≤ Real.exp (∑ I ∈ T, 2*u I) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert I T hI ih =>
          rw [Finset.prod_insert hI, Finset.sum_insert hI, norm_mul, Real.exp_add]
          exact mul_le_mul (localBound I) ih (norm_nonneg _) (Real.exp_pos _).le
    exact pf.trans <| Real.exp_le_exp.mpr (hsum.sum_le_tsum T (fun I _ => by
      exact mul_nonneg (by norm_num) (hu I)))
  change ‖∏' I, term I‖ ≤ Real.exp B
  by_cases hprod : Multipliable term
  · apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hprod.hasProd)
    exact Eventually.of_forall hpartial
  · rw [tprod_eq_one_of_not_multipliable hprod, norm_one]
    exact Real.one_le_exp (tsum_nonneg fun I => mul_nonneg (by norm_num) (hu I))

/-- Mathlib's positive residue precludes a uniform norm bound on the real ray. -/
theorem dedekindZeta_not_bounded :
    ¬ ∃ C : ℝ, ∀ s : ℝ, 1 < s → ‖NumberField.dedekindZeta K s‖ ≤ C := by
  rintro ⟨C,hC⟩
  have hzero : Tendsto (fun s : ℝ => ‖(s : ℂ)-1‖ * C) (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => ‖(s : ℂ)-1‖ * C) := by fun_prop
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun s : ℝ => ‖(s : ℂ)-1‖ * ‖NumberField.dedekindZeta K s‖)
      (𝓝[>] 1) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun s => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ hzero
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _)
  have hpole := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have hp : Tendsto (fun s : ℝ => ‖(s : ℂ)-1‖ * ‖NumberField.dedekindZeta K s‖)
      (𝓝[>] 1) (𝓝 (NumberField.dedekindZeta_residue K)) := by
    simpa [norm_mul, abs_of_pos (NumberField.dedekindZeta_residue_pos K)] using hpole
  exact (NumberField.dedekindZeta_residue_ne_zero K) (tendsto_nhds_unique hp hh)

end
end W39.DegreeOne

#print axioms W39.DegreeOne.euler_products_bounded
#print axioms W39.DegreeOne.dedekindZeta_not_bounded
