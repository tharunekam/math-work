import FleetHelpers.OccupancyPairedClock

open scoped BigOperators

namespace FleetHelpers.OccupancyOverlapRepair

open FleetHelpers.OccupancyIntervalAssociation

/-- The two parents' shared constraint is represented by s and their
identically distributed separate constraints by d. -/
theorem overlap_pair_identity (s d : ℝ) :
    1 - 2 * (s * d) + s * d^2 = 1 - s + s * (1-d)^2 := by
  ring

/-- Exact overlap correction versus a product of marginal survivals. -/
theorem overlap_pair_ge (s d : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (1-s*d)^2 ≤ 1 - 2 * (s*d) + s*d^2 := by
  have h := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs1)) (sq_nonneg d)
  nlinarith only [h]

theorem overlap_pair_nonneg (s d : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 1 - 2 * (s*d) + s*d^2 := by
  rw [overlap_pair_identity]
  exact add_nonneg (sub_nonneg.mpr hs1) (mul_nonneg hs (sq_nonneg _))

/-- The survival increases when the shared and separate constraint
probabilities decrease. -/
theorem overlap_pair_antitone (s₁ s₂ d₁ d₂ : ℝ)
    (hs : 0 ≤ s₁) (hss : s₁ ≤ s₂) (hd : 0 ≤ d₁)
    (hdd : d₁ ≤ d₂) (hd2 : d₂ ≤ 1) :
    1 - 2*(s₂*d₂) + s₂*d₂^2 ≤ 1 - 2*(s₁*d₁) + s₁*d₁^2 := by
  have hd₂ : 0 ≤ d₂ := le_trans hd hdd
  have ha : 0 ≤ 2-d₂ := by linarith
  have hb : 0 ≤ 2-d₁-d₂ := by linarith
  have h₁ := mul_nonneg (sub_nonneg.mpr hss) (mul_nonneg hd₂ ha)
  have h₂ := mul_nonneg hs (mul_nonneg (sub_nonneg.mpr hdd) hb)
  nlinarith only [h₁, h₂]

/-- Directed joint-probability lower bounds and marginal upper bounds
give a lower bound for inclusion-exclusion. -/
theorem directed_pair_lower (v V w W x X y Y : ℝ)
    (hv : 0 ≤ v) (hV : v ≤ V) (hx : 0 ≤ x) (hX : x ≤ X)
    (hw : 0 ≤ w) (hW : w ≤ W) (hy : 0 ≤ y) (hY : y ≤ Y) :
    1 - 2*V*X + w*y ≤ 1 - 2*v*x + W*Y := by
  have h₁ : v*x ≤ V*X := mul_le_mul hV hX hx (le_trans hv hV)
  have h₂ : w*y ≤ W*Y := mul_le_mul hW hY hy (le_trans hw hW)
  linarith

/-- The exact finite-sample overlap-pair mean is linear in its two
competition-factor moments. -/
theorem overlap_moment_identity {ι : Type*} (s : Finset ι)
    (w f g : ι → ℝ) (v a : ℝ) (hn : (∑ i ∈ s, w i) = 1) :
    clockMean s w (fun x => 1 - 2*v*f x + a*g x) =
      1 - 2*v*clockMean s w f + a*clockMean s w g := by
  unfold clockMean
  calc
    _ = ∑ i ∈ s, (w i - (2*v)*(w i*f i) + a*(w i*g i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hn]

end FleetHelpers.OccupancyOverlapRepair
