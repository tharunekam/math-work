import WilsonSmearCompactness
import WilsonLocalSmearBound

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonBoxCount MeasureTheory Filter Set
open scoped Topology

theorem test_radius {E : Type*} [NormedAddCommGroup E] (f : E → ℂ) (h : HasCompactSupport f) :
    ∃ r : ℕ, ∀ x, f x ≠ 0 → ‖x‖ ≤ (r:ℝ) := by
  obtain ⟨R,hR⟩ := (h.image continuous_norm).bddAbove
  exact ⟨⌈R⌉₊,fun x hx => (hR ⟨x,subset_tsupport f hx,rfl⟩).trans (Nat.le_ceil R)⟩

theorem pair_smear_local (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (N : ℕ) (q : PairTest) (r : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ y, ‖q.test y‖ ≤ B) (support : ∀ y, q.test y ≠ 0 → ‖y‖ ≤ (r:ℝ)) :
    ‖pairSmear g s haar N q‖ ≤ (2*(r:ℝ)+1)^8*B := by
  let C := family g s haar hp hh
  simpa only [pairSmear,C,mul_one,show (4*2:ℕ)=8 by decide] using (local_smear_bound C N q.box r _ q.test hb (by norm_num : (0:ℝ) ≤ 1)
    bound support (pair_moment_bound g hg s hs haar N q))

theorem moving_box_smear_limits {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 ≤ s) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (q : ℕ → I → PairTest) (R : I → ℕ) (B : I → ℝ) (hb : ∀ i, 0 ≤ B i)
    (bound : ∀ n i y, ‖(q n i).test y‖ ≤ B i)
    (support : ∀ n i y, (q n i).test y ≠ 0 → ‖y‖ ≤ (R i:ℝ))
    (S : Set (I → ℂ)) (closed : IsClosed S)
    (visits : ∃ᶠ n : ℕ in atTop, (fun i => pairSmear g s haar n (q n i)) ∈ S) :
    ∃ (φ : ℕ → ℕ) (z : I → ℂ), StrictMono φ ∧ z ∈ S ∧
      (∀ i, ‖z i‖ ≤ (2*(R i:ℝ)+1)^8*B i) ∧
      ∀ i, Tendsto (fun n => pairSmear g s haar (φ n) (q (φ n) i)) atTop (𝓝 (z i)) :=
  selected_complex_limits _ _ (fun n i => pair_smear_local g hg s hs haar n (q n i) (R i)
    (hb i) (bound n i) (support n i)) S closed visits

end W9061591.WilsonUV
