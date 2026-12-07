import WilsonFamilyConstruction

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology

theorem support_radius_all {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∃ r : ℕ, ∀ y ∈ tsupport t, ‖y‖ ≤ (r:ℝ) := by
  have hc : IsCompact (tsupport t) := TestFunctionClass.map_hasCompactSupport t
  obtain ⟨R,hR⟩ := (hc.image continuous_norm).bddAbove
  exact ⟨⌈R⌉₊,fun y hy => (hR ⟨y,hy,rfl⟩).trans (Nat.le_ceil R)⟩

theorem eventually_suitable {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p : ℕ in atTop, C.suitable p t := by
  obtain ⟨r,hr⟩ := support_radius_all t
  have growth : Tendsto (fun p => ((C.period p).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [growth.eventually (eventually_gt_atTop (2*(r:ℝ)))] with p hp
  intro y hy i a
  have h := (PiLp.norm_apply_le (y i) a).trans ((PiLp.norm_apply_le y i).trans (hr y hy))
  rw [Real.norm_eq_abs] at h
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

end W9061591.WilsonUV
