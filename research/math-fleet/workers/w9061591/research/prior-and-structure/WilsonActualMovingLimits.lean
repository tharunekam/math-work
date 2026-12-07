import WilsonMovingBoxLimits

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction MeasureTheory Filter Set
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

theorem actual_moving_limits {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 ≤ s) (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (q : I → PairTest) (vol : ℕ → ℕ) (hv : Tendsto vol atTop atTop) :
    ∃ (φ : ℕ → ℕ) (z : I → ℂ), StrictMono φ ∧
      (∀ i, Tendsto (fun n => pairSmear g s haar (φ n) {q i with box := vol (φ n)}) atTop (𝓝 (z i))) ∧
      ∀ i, ∀ᶠ n : ℕ in atTop, (family g s haar hp hh).suitable (vol (φ n)) (q i).test := by
  choose R hR using fun i => support_radius_all (q i).test
  have bounding (i : I) : ∃ B : ℝ, ∀ y, ‖(q i).test y‖ ≤ B :=
    (map_continuous (q i).test).bounded_above_of_compact_support (TestFunctionClass.map_hasCompactSupport (q i).test)
  choose B hB using bounding
  let d := fun n i => {q i with box := vol n}
  have bound (n : ℕ) (i : I) (y) : ‖(d n i).test y‖ ≤ B i := hB i y
  have support (n : ℕ) (i : I) (y) (hy : (d n i).test y ≠ 0) : ‖y‖ ≤ (R i : ℝ) :=
    hR i y (subset_tsupport (q i).test hy)
  obtain ⟨φ,z,m,_,_,cv⟩ := moving_box_smear_limits g hg s hs haar d R B
    (fun i => (norm_nonneg _).trans (hB i 0)) bound support univ isClosed_univ
    (Eventually.of_forall (fun _ => mem_univ _)).frequently
  exact ⟨φ,z,m,cv,fun i => (hv.comp m.tendsto_atTop).eventually (eventually_suitable _ (q i).test)⟩

end W9061591.WilsonUV
