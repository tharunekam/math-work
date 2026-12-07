import WilsonActualMovingLimits
import WilsonMeshSubsequence

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonReindex MeasureTheory Filter Set
open scoped Topology

theorem iterated_pair_limits {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 < s) (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (q : I → PairTest) :
    ∃ (φ : ℕ → ℕ) (m : StrictMono φ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      let C := meshSubsequence (family g s haar hp hh) φ m
      WilsonRegularity C ∧ ∀ i,
        (∀ᶠ k : ℕ in atTop, C.suitable (ψ k) (q i).test) ∧ ∃ row : ℕ → ℂ,
        (∀ p, Tendsto (fun N => C.smear N p (fun a =>
          standardizedTrace g s haar ((q i).directions a).val.1 ((q i).directions a).val.2) (q i).test)
          atTop (𝓝 (row p))) ∧ ∃ z : ℂ, Tendsto (fun k => row (ψ k)) atTop (𝓝 z) := by
  choose R hR using fun i => support_radius_all (q i).test
  have bounding (i : I) : ∃ B : ℝ, ∀ y, ‖(q i).test y‖ ≤ B :=
    (map_continuous (q i).test).bounded_above_of_compact_support (TestFunctionClass.map_hasCompactSupport (q i).test)
  choose B hB using bounding
  let cap := fun i => (2*(R i:ℝ)+1)^8*B i
  let v := fun (N : ℕ) (t : I×ℕ) => pairSmear g s haar N {q t.1 with box := t.2}
  have bounded (N : ℕ) (t : I×ℕ) : ‖v N t‖ ≤ cap t.1 := by
    apply pair_smear_local g hg s hs.le haar N {q t.1 with box := t.2} (R t.1)
    · exact (norm_nonneg _).trans (hB t.1 0)
    · exact hB t.1
    · exact fun y hy => hR t.1 _ (subset_tsupport (q t.1).test hy)
  obtain ⟨φ,row,m,_,rowBound,uv⟩ := selected_complex_limits v (fun t => cap t.1) bounded univ isClosed_univ
    (Eventually.of_forall (fun _ => mem_univ _)).frequently
  obtain ⟨ψ,z,sm,_,_,vol⟩ := selected_complex_limits (fun p i => row (i,p)) cap
    (fun p i => rowBound (i,p)) univ isClosed_univ (Eventually.of_forall (fun _ => mem_univ _)).frequently
  refine ⟨φ,m,ψ,sm,regular (family_regular g s hs haar hp hh) φ m,?_⟩
  intro i
  refine ⟨sm.tendsto_atTop.eventually (eventually_suitable (family g s haar hp hh) (q i).test),fun p => row (i,p),?_,z i,vol i⟩
  exact fun p => uv (i,p)

end W9061591.WilsonUV
