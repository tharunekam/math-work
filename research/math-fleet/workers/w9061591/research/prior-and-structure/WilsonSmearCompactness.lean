import WilsonNormalizedPairs
import WilsonBareActionSmear
import Mathlib.Topology.Sequences

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction MeasureTheory Filter Set
open scoped Topology BigOperators

structure PairTest where
  box : ℕ
  directions : Fin 2 → Directions
  test : WilsonFamily.SeparatedTest 2

noncomputable def pairSmear (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] (N : ℕ) (q : PairTest) : ℂ :=
  (family g s haar hp hh).smear N q.box
    (fun i => standardizedTrace g s haar (q.directions i).val.1 (q.directions i).val.2) q.test

theorem pair_moment_bound (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (N : ℕ) (q : PairTest) (x : Fin 2 → Site (latticeSize N q.box)) :
    ‖(family g s haar hp hh).finiteMoment N q.box
        (fun i => standardizedTrace g s haar (q.directions i).val.1 (q.directions i).val.2) x‖ ≤ 1 := by
  change ‖∫ U, ∏ i : Fin 2, (standardizedTrace g s haar
    (q.directions i).val.1 (q.directions i).val.2).value N q.box (x i) U ∂law g s haar N q.box‖ ≤ 1
  simp only [Fin.prod_univ_two]
  exact trace_pair_bound g hg s hs haar _ _ _ _ (q.directions 0).property.ne
    (q.directions 1).property.ne N q.box _ _

theorem pair_smear_bound (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (N : ℕ) (q : PairTest) {B : ℝ} (hB : 0 ≤ B) (bound : ∀ x, ‖q.test x‖ ≤ B) :
    ‖pairSmear g s haar N q‖ ≤ (((family g s haar hp hh).period q.box).val : ℝ)^8*B := by
  let C := family g s haar hp hh
  simpa only [pairSmear,C,mul_one,show (4*2:ℕ)=8 by decide] using
    (smear_bound C N q.box _ q.test hB bound (pair_moment_bound g hg s hs haar N q))

theorem selected_complex_limits {I : Type*} [Countable I] (v : ℕ → I → ℂ) (B : I → ℝ)
    (bound : ∀ n i, ‖v n i‖ ≤ B i) (S : Set (I → ℂ)) (hc : IsClosed S)
    (visits : ∃ᶠ n : ℕ in atTop, v n ∈ S) :
    ∃ (φ : ℕ → ℕ) (z : I → ℂ), StrictMono φ ∧ z ∈ S ∧
      (∀ i, ‖z i‖ ≤ B i) ∧ ∀ i, Tendsto (fun n => v (φ n) i) atTop (𝓝 (z i)) := by
  let D := univ.pi (fun i => Metric.closedBall (0:ℂ) (B i))
  have compact : IsCompact D := isCompact_univ_pi (fun i => isCompact_closedBall (0:ℂ) (B i))
  have all (n : ℕ) : v n ∈ D := by
    intro i _
    simpa only [Metric.mem_closedBall,dist_zero_right] using bound n i
  have freq : ∃ᶠ n : ℕ in atTop, v n ∈ D ∩ S := visits.mono fun n h => ⟨all n,h⟩
  obtain ⟨z,hz,φ,sm,cv⟩ := (compact.inter_right hc).tendsto_subseq' freq
  refine ⟨φ,z,sm,hz.2,?_,?_⟩
  · intro i
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1 i (mem_univ i)
  · intro i
    exact (continuous_apply i).continuousAt.tendsto.comp cv

set_option maxHeartbeats 1600000 in
theorem countable_smear_limits {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 ≤ s) (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (q : I → PairTest) (B : I → ℝ) (hb : ∀ i, 0 ≤ B i) (bound : ∀ i x, ‖(q i).test x‖ ≤ B i)
    (S : Set (I → ℂ)) (hc : IsClosed S) (visits : ∃ᶠ n : ℕ in atTop, (fun i => pairSmear g s haar n (q i)) ∈ S) :
    ∃ (φ : ℕ → ℕ) (z : I → ℂ), StrictMono φ ∧ z ∈ S ∧
      (∀ i, ‖z i‖ ≤ (((family g s haar hp hh).period (q i).box).val : ℝ)^8 * B i) ∧
      ∀ i, Tendsto (fun n => pairSmear g s haar (φ n) (q i)) atTop (𝓝 (z i)) :=
  selected_complex_limits (fun n i => pairSmear g s haar n (q i))
    (fun i => (((family g s haar hp hh).period (q i).box).val : ℝ)^8 * B i)
    (fun n i => pair_smear_bound g hg s hs haar n (q i) (hb i) (bound i)) S hc visits

set_option maxHeartbeats 1600000 in
theorem retained_separated_smear {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 ≤ s) (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (q : I → PairTest) (B : I → ℝ) (hb : ∀ i, 0 ≤ B i) (bound : ∀ i x, ‖(q i).test x‖ ≤ B i)
    (i : I) {ε : ℝ} (e : 0 < ε) (witness : ∃ᶠ n : ℕ in atTop, ε ≤ ‖pairSmear g s haar n (q i)‖) :
    ∃ (φ : ℕ → ℕ) (z : I → ℂ), StrictMono φ ∧ z i ≠ 0 ∧
      ∀ j, Tendsto (fun n => pairSmear g s haar (φ n) (q j)) atTop (𝓝 (z j)) := by
  let S : Set (I → ℂ) := {z | ε ≤ ‖z i‖}
  have closed : IsClosed S := isClosed_le continuous_const (continuous_apply i).norm
  obtain ⟨φ,z,mono,hz,_,conv⟩ := countable_smear_limits g hg s hs haar q B hb bound S closed witness
  exact ⟨φ,z,mono,norm_pos_iff.mp (e.trans_le hz),conv⟩

end W9061591.WilsonUV
