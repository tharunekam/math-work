import WilsonBareHolonomy

/-!
# Bare plaquette flatness along every registered running-coupling family

The running axiom controls the coupling uniformly over the physical
volumes. As the common denominator tends to infinity this forces each
unscaled elementary holonomy to concentrate at the identity. The estimate
concerns unrenormalized observables of a single elementary square.
-/

namespace W9061591.WilsonFreeEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology

theorem running_uniformly_large {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C) (b : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, b ≤ C.beta N p := by
  obtain ⟨s,hs,ratio⟩ := h.running
  let L := fun N => Real.log ((C.denominator N).val : ℝ)
  have logGrowth : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  have amplified : Tendsto (fun N => s/2 * L N) atTop atTop := logGrowth.const_mul_atTop (half_pos hs)
  filter_upwards [ratio (s/2) (half_pos hs),logGrowth.eventually (eventually_gt_atTop 0),
    amplified.eventually (eventually_ge_atTop b)] with N r positive large
  intro p
  have near : |C.beta N p/L N-s| < s/2 := by simpa only [L,WilsonFamily.mesh,inv_inv] using r p
  have half : s/2 < C.beta N p/L N := by linarith [(abs_lt.mp near).1]
  exact large.trans ((lt_div_iff₀ positive).mp half).le

theorem running_holonomy_flatness {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C)
    {O : Set g.image} (openO : IsOpen O) (oneO : 1 ∈ O) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (x : Site (C.period p * C.denominator N)) (d : Directions),
      (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).real
        {U | plaquette U x d.val.1 d.val.2 ∉ O} < δ := by
  have := C.probability
  have := C.invariantHaar
  obtain ⟨B,hB⟩ := eventually_flat_plaquette g C.haar openO oneO pos
  filter_upwards [running_uniformly_large h B] with N hN
  exact fun p x d => hB _ (hN p) _ x d

end W9061591.WilsonFreeEnergy
