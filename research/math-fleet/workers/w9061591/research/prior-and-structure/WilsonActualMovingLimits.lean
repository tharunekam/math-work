import WilsonMovingBoxLimits
import WilsonSuitableTests

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction MeasureTheory Filter Set
open scoped Topology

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
