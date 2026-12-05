import W34VerifiedLowerBridge
import W34ExtremalRestriction

/-! # Exact root equivalence with the limsup of the actual finite maxima -/

open Filter Topology
open scoped Asymptotics

namespace W34RootLimsup

open W34B3 W34Maximum W34UpstreamBridge W34IntervalRoot W34ExtremalRestriction

theorem maximumDensity_nonneg (N : ℕ) : 0 ≤ maximumDensity N := by
  unfold maximumDensity
  positivity

theorem upperLimit_nonneg : 0 ≤ upperLimit := by
  apply Filter.le_limsup_of_le maximumDensity_bounded
  intro b hb
  obtain ⟨N,hN⟩ := hb.exists
  exact (maximumDensity_nonneg N).trans hN

theorem cubic_upper_of_limsup (h : upperLimit ≤ 1) : UniformCubicUpper := by
  intro ε he
  filter_upwards [eventual_maximumDensity he,Filter.eventually_ge_atTop 1] with N hn hN
  intro A hs hb
  have hN' : (0:ℝ) < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hv : maximumDensity N ≤ 1+ε := hn.le.trans (add_le_add_right h _)
  have hm := (div_le_iff₀ hN').mp hv
  have hcard : (A.card:ℝ) ≤ (Erdos241.f N 3:ℝ) := by
    rw [f_eq_maxCard]
    exact_mod_cast card_le_maxCard hs hb
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3).trans hm

theorem limsup_of_cubic_upper (h : UniformCubicUpper) : upperLimit ≤ 1 := by
  have hc : atTop.IsCoboundedUnder (· ≤ ·) maximumDensity :=
    Filter.isCoboundedUnder_le_of_eventually_le _ (Filter.Eventually.of_forall maximumDensity_nonneg)
  apply (Filter.limsup_le_iff' hc maximumDensity_bounded).mpr
  intro y hy
  filter_upwards [h (y-1) (sub_pos.mpr hy),Filter.eventually_ge_atTop 1] with N hbound hn
  obtain ⟨A,hs,hb,hA⟩ := exists_maximizer N 3
  have H := hbound A hs hb
  unfold maximumDensity
  apply (div_le_iff₀ (show (0:ℝ) < (N:ℝ) by exact_mod_cast (show 0 < N by omega))).mpr
  rw [f_eq_maxCard,← hA]
  linarith only [H]

theorem eventual_lower_density {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, (1-δ)^3 ≤ maximumDensity N := by
  obtain ⟨η,hη,hlow⟩ := OMA.solution
  filter_upwards [Asymptotics.isLittleO_iff.mp hη hd,hlow,Filter.eventually_ge_atTop 1]
    with N hsmall hl hN
  change (1+η N)*radius N ≤ (Erdos241.f N 3:ℝ) at hl
  have hη' : |η N| ≤ δ := by simpa [Real.norm_eq_abs] using hsmall
  have hcoef : 1-δ ≤ 1+η N := by linarith only [(abs_le.mp hη').1]
  have hr := (mul_le_mul_of_nonneg_right hcoef (radius_nonneg N)).trans hl
  have hpow := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hd') (radius_nonneg N)) hr 3
  rw [mul_pow,radius_cube] at hpow
  exact (le_div_iff₀ (show (0:ℝ) < (N:ℝ) by exact_mod_cast (show 0 < N by omega))).mpr hpow

theorem one_le_upperLimit : 1 ≤ upperLimit := by
  by_contra! hh
  let δ := (1-upperLimit)/6
  have he : 0 < δ := by dsimp [δ]; linarith only [hh]
  have he' : δ ≤ 1 := by dsimp [δ]; linarith only [upperLimit_nonneg]
  have h := (eventual_lower_density he he').and (eventual_maximumDensity he)
  obtain ⟨N,hl,hu⟩ := h.exists
  have hcube : 1-3*δ ≤ (1-δ)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg δ) (show 0 ≤ 3-δ by linarith only [he'])]
  have hn : 1-3*δ < upperLimit+δ := (hcube.trans hl).trans_lt hu
  dsimp [δ] at hn
  linarith only [hn,hh]

theorem root_iff_upperLimit_one :
    (type_of% @Erdos241.erdos_241) ↔ upperLimit=1 := by
  rw [W34VerifiedLowerBridge.root_iff_cubic_upper]
  exact ⟨fun h => le_antisymm (limsup_of_cubic_upper h) one_le_upperLimit,
    fun h => cubic_upper_of_limsup h.le⟩

end W34RootLimsup
