import WilsonTestBlocks
import WilsonMeshSubsequence

namespace W9061591.WilsonTestBlocks
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonUV WilsonBoxCount MeasureTheory
open scoped BigOperators

theorem smear_sub {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (v : Fin n → C.Token) (a b : WilsonFamily.SeparatedTest n) :
    C.smear N p v (a-b) = C.smear N p v a - C.smear N p v b := by
  unfold WilsonFamily.smear
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact sub_mul _ _ _

abbrev Label := ℕ × (Fin 2 → Directions)

noncomputable def observable (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (N p : ℕ) (j : Label) (f : Block j.1) : ℂ :=
  pairSmear g s haar N ⟨p,j.2,(representative f).val⟩

theorem observable_lipschitz (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    (N p : ℕ) (j : Label) (f h : Block j.1) :
    dist (observable g s haar N p j f) (observable g s haar N p j h) ≤
      (2*(j.1:ℝ)+1)^8*dist f h := by
  let C := family g s haar hp hh
  let v : Fin 2 → C.Token := fun a => by
    change LocalObservable g
    exact standardizedTrace g s haar (j.2 a).val.1 (j.2 a).val.2
  rw [dist_eq_norm]
  change ‖C.smear N p v (representative f).val-C.smear N p v (representative h).val‖ ≤ _
  rw [← smear_sub]
  simpa only [mul_one] using local_smear_bound C N p j.1 v
    ((representative f).val-(representative h).val) dist_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (difference_bound f h) (difference_support f h)
    (pair_moment_bound g hg s hs haar N ⟨p,j.2,(representative f).val⟩)

theorem observable_bounded (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (j : Label) (f : Block j.1) :
    ∃ B : ℝ, ∀ N p, ‖observable g s haar N p j f‖ ≤ B := by
  let t := (representative f).val
  obtain ⟨A,hA⟩ := (map_continuous t).bounded_above_of_compact_support (TestFunctionClass.map_hasCompactSupport t)
  exact ⟨(2*(j.1:ℝ)+1)^8*A,fun N p => pair_smear_local g hg s hs haar N ⟨p,j.2,t⟩ j.1
    ((norm_nonneg _).trans (hA 0)) hA (representative f).property⟩

end W9061591.WilsonTestBlocks
