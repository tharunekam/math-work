import PriorCoefficientOne
import WPReciprocal
import WPReflection

/-!
Real signs for the number-field elliptic-curve L-series and its meromorphic continuations.
The coefficient at one is reproduced verbatim from @joaonevess, upstream #143895.
@Zrix790 previously recorded the real-axis limit at infinity on the registered BSD desk.
The Hasse and convergence credits are given in WPReciprocal and the reflection credits in WPReflection.
-/

open Complex Filter Set
open scoped ComplexConjugate Topology Classical

namespace WPRealAxisSign

variable {K : Type*} [Field K] [NumberField K]

/-- The real Dirichlet series is strictly positive along its whole real convergence ray,
even though individual Dirichlet coefficients of an elliptic curve can be negative. -/
theorem positive_on_real_ray (E : WeierstrassCurve K) {x : ℝ} (hx : 3 / 2 < x) :
    0 < (E.LSeries x).re := by
  let a : ℕ → ℂ := (↑) ∘ E.LFunction
  let f : ℝ → ℝ := fun t ↦ (E.LSeries t).re
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      BSDResearch.LSeriesSummable_of_three_halves_lt_re E (s := (y : ℂ)) (by simpa using hy)
  have ht := LSeries.tendsto_atTop (lt_of_le_of_lt habs (EReal.coe_lt_top _))
  have ha : a 1 = 1 := by simp [a, A5Anchor.LFunction_one]
  rw [ha] at ht
  have hlim : Tendsto f atTop (𝓝 1) := by
    simpa [f, a, WeierstrassCurve.LSeries, Function.comp_def] using
      (Complex.continuous_re.continuousAt.tendsto.comp ht)
  have hcont : ContinuousOn f (Ioi (3 / 2)) := by
    intro t ht
    have ha : AnalyticAt ℂ (LSeries a) (t : ℂ) := by
      apply LSeries_analyticOnNhd
      exact habs.trans_lt (by exact_mod_cast (show (3 / 2 : ℝ) < t from ht))
    exact (Complex.continuous_re.continuousAt.comp
      (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  by_contra! hx'
  obtain ⟨t, ht, hzero⟩ := isPreconnected_Ioi.intermediate_value_Ico
    (show x ∈ Ioi (3 / 2 : ℝ) from hx) (le_principal_iff.2 (eventually_gt_atTop _)) hcont hlim
    (show (0 : ℝ) ∈ Ico (f x) 1 from ⟨hx', zero_lt_one⟩)
  have him : (E.LSeries t).im = 0 := Complex.conj_eq_iff_im.mp (by
    simpa using (WPReflection.LSeries_conj E (t : ℂ)).symm)
  exact WPReciprocal.LSeries_ne_zero E (s := (t : ℂ)) (by exact ht)
    (Complex.ext (by simpa [f] using hzero) (by simpa using him))

/-- The sign of the first nonzero Laurent coefficient is exactly the sign seen just
to the right on the real axis. This also covers the zero germ and negative orders. -/
theorem leading_positive_iff_right (E : WeierstrassCurve K) {L : ℂ → ℂ}
    (hm : Meromorphic L) (hL : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) (x : ℝ) :
    0 < (meromorphicTrailingCoeffAt L (x : ℂ)).re ↔
      ∀ᶠ t : ℝ in 𝓝[>] x, 0 < (L t).re := by
  have hι : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (ne_of_gt ht)
  let k : ℤ := -(meromorphicOrderAt L (x : ℂ)).untop₀
  have hnorm : Tendsto (fun t : ℝ ↦ ((t : ℂ) - x) ^ k * L t) (𝓝[>] x)
      (𝓝 (meromorphicTrailingCoeffAt L (x : ℂ))) := by
    simpa [k, Function.comp_def, Pi.smul_apply, smul_eq_mul] using
      ((hm (x : ℂ)).tendsto_nhds_meromorphicTrailingCoeffAt.comp hι)
  have hreal : Tendsto (fun t : ℝ ↦ (t-x) ^ k * (L t).re) (𝓝[>] x)
      (𝓝 (meromorphicTrailingCoeffAt L (x : ℂ)).re) := by
    simpa only [Function.comp_def, ← Complex.ofReal_sub, ← Complex.ofReal_zpow,
      Complex.re_ofReal_mul] using (Complex.continuous_re.continuousAt.tendsto.comp hnorm)
  constructor
  · intro h
    filter_upwards [hreal.eventually (Ioi_mem_nhds h), self_mem_nhdsWithin] with t hprod ht
    exact (mul_pos_iff_of_pos_left (zpow_pos (sub_pos.mpr ht) k)).mp hprod
  · intro hp
    have hnonneg : 0 ≤ (meromorphicTrailingCoeffAt L (x : ℂ)).re := by
      apply ge_of_tendsto hreal
      filter_upwards [hp, self_mem_nhdsWithin] with t hpos ht
      exact (mul_pos (zpow_pos (sub_pos.mpr ht) k) hpos).le
    have hfinite : meromorphicOrderAt L (x : ℂ) ≠ ⊤ := by
      intro htop
      have hz := hι.eventually (meromorphicOrderAt_eq_top_iff.1 htop)
      obtain ⟨t, hzero, hpos⟩ := (hz.and hp).exists
      simpa [hzero] using hpos
    have hne := (hm (x : ℂ)).meromorphicTrailingCoeffAt_ne_zero hfinite
    refine lt_of_le_of_ne hnonneg fun heq ↦ hne (Complex.ext ?_ ?_)
    · simpa using heq.symm
    · simpa using WPReflection.trailingCoeff_im_eq_zero E hm hL x

end WPRealAxisSign

#print axioms WPRealAxisSign.positive_on_real_ray
#print axioms WPRealAxisSign.leading_positive_iff_right
