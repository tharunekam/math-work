module

public import LeadingPole
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace ProfiniteDomain.ArithmeticPole

open Filter Topology

noncomputable def shiftedDedekindReal (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  (NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ)).re

/-- The existing class number formula gives a positive real-axis residue
after translating the pole from one to zero. -/
theorem dedekind_real_residue (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => t * shiftedDedekindReal K t) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
  have hshift : Tendsto (fun t : ℝ => t + 1) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous (fun t : ℝ => t + 1) := by fun_prop
      simpa using (h.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 1 < t + 1
      change 0 < t at ht
      linarith
  have h := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hshift
  have hr := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def, shiftedDedekindReal, Complex.mul_re] using hr

/-- Every number field contributes one logarithmic pole. This conclusion uses
the proved class number formula and no unproved analytic assumptions. -/
theorem dedekind_log_order_one (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => Real.log (shiftedDedekindReal K t) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hp := dedekind_real_residue K
  have hc := NumberField.dedekindZeta_residue_pos K
  have hpos := (tendsto_order.1 hp).1 0 hc
  have hpole : Tendsto
      (fun t : ℝ => t ^ (1 : ℕ) * Real.exp (Real.log (shiftedDedekindReal K t)))
      (𝓝[>] 0) (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin, hpos] with t ht hprod
    have ht' : 0 < t := ht
    have hz : 0 < shiftedDedekindReal K t := pos_of_mul_pos_left (by simpa only [mul_comm] using hprod) ht'.le
    simp only [pow_one, Real.exp_log hz]
  simpa only [Nat.cast_one] using
    (ProfiniteDomain.LogEulerTail.normalized_log_of_real_pole
      (fun t => Real.log (shiftedDedekindReal K t)) 1 hc hpole)

end ProfiniteDomain.ArithmeticPole
