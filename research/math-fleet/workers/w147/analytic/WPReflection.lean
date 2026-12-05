import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Tactic.NormNum

/-!
Conjugation and the leading Laurent coefficient in the number-field BSD formulation.
The integer-coefficient symmetry follows @goncalomsdias's weakBSD R3.H1.R2.H2.R1.H1.
That earlier work treats the analytic completed function and its normalized logarithmic
derivative. The germ identity adapts formal-conjectures' HasseWeil.HasMeromorphicContinuation.unique,
copyright 2026 The Formal Conjectures Authors, under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
-/

open Complex Filter
open scoped ComplexConjugate Topology

namespace WPReflection

variable {K : Type*} [Field K] [NumberField K]

theorem LSeries_conj (E : WeierstrassCurve K) (s : ℂ) :
    E.LSeries (conj s) = conj (E.LSeries s) := by
  unfold WeierstrassCurve.LSeries LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hz := Complex.cpow_conj (n : ℂ) s
        (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
    rw [Complex.conj_natCast] at hz
    rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', map_div₀, hz]
    simp [Function.comp_apply]

private theorem analytic_reflect {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 z) (𝓝 (conj z)) := Complex.continuous_conj.continuousAt
  filter_upwards [hconj.eventually h] with w hw
  simpa using hw.conj_conj

private theorem meromorphic_reflect {L : ℂ → ℂ} (hL : Meromorphic L) :
    Meromorphic (conj ∘ L ∘ conj) := by
  intro z
  obtain ⟨n, hn⟩ := hL (conj z)
  refine ⟨n, ?_⟩
  simpa [Function.comp_def, smul_eq_mul] using (analytic_reflect (z := z) hn)

theorem reflection_germ (E : WeierstrassCurve K) {L : ℂ → ℂ} (hm : Meromorphic L)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) (z : ℂ) :
    L =ᶠ[𝓝[≠] z] (conj ∘ L ∘ conj) := by
  let Lr := conj ∘ L ∘ conj
  have hm' : Meromorphic Lr := meromorphic_reflect hm
  have hright (s : ℂ) (hs : 3 / 2 < s.re) : L s = Lr s := by
    change L s = conj (L (conj s))
    rw [hL s hs, hL (conj s) (by simpa using hs), LSeries_conj]
    simp
  have hanchor : meromorphicOrderAt (L - Lr) 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num)) fun s hs ↦ sub_eq_zero.2 (hright s hs)
  have hzero : meromorphicOrderAt (L - Lr) z = ⊤ := not_not.1 fun hz ↦
    (hm.sub hm').exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨z, hz⟩ 2 hanchor
  exact (meromorphicOrderAt_eq_top_iff.1 hzero).mono fun s hs ↦ sub_eq_zero.1 hs

/-- Every real center of a global meromorphic match has a real leading coefficient, including
at poles and zeros. The center's isolated assigned value may be arbitrary. -/
theorem trailingCoeff_im_eq_zero (E : WeierstrassCurve K) {L : ℂ → ℂ} (hm : Meromorphic L)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) (x : ℝ) :
    (meromorphicTrailingCoeffAt L (x : ℂ)).im = 0 := by
  have hι : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (ne_of_gt ht)
  have hreal : ∀ᶠ t : ℝ in 𝓝[>] x, conj (L t) = L t := by
    filter_upwards [hι.eventually (reflection_germ E hm hL (x : ℂ))] with t ht
    simpa [Function.comp_def] using ht.symm
  let k : ℤ := -(meromorphicOrderAt L (x : ℂ)).untop₀
  let f : ℝ → ℂ := fun t ↦ ((t : ℂ) - x) ^ k * L t
  have hf : Tendsto f (𝓝[>] x) (𝓝 (meromorphicTrailingCoeffAt L (x : ℂ))) := by
    simpa [f, k, Function.comp_def, Pi.smul_apply, smul_eq_mul] using
      ((hm (x : ℂ)).tendsto_nhds_meromorphicTrailingCoeffAt.comp hι)
  have heq : (conj ∘ f) =ᶠ[𝓝[>] x] f := by
    filter_upwards [hreal] with t ht
    simp [f, ht]
  exact Complex.conj_eq_iff_im.mp (tendsto_nhds_unique
    (Complex.continuous_conj.continuousAt.tendsto.comp hf) (hf.congr' heq.symm))

/-- The central complex coefficient identity in the WP target reduces to a real equality. -/
theorem central_coefficient_eq_real_iff (E : WeierstrassCurve K) {L : ℂ → ℂ}
    (hm : Meromorphic L) (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) (value : ℝ) :
    meromorphicTrailingCoeffAt L 1 = (value : ℂ) ↔
      (meromorphicTrailingCoeffAt L 1).re = value := by
  constructor
  · intro h
    simpa using congrArg Complex.re h
  · intro h
    apply Complex.ext h
    simpa using trailingCoeff_im_eq_zero E hm hL 1

end WPReflection

#print axioms WPReflection.LSeries_conj
#print axioms WPReflection.reflection_germ
#print axioms WPReflection.trailingCoeff_im_eq_zero
#print axioms WPReflection.central_coefficient_eq_real_iff
