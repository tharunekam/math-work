import AlternatingDivisors
import FiniteBandCells
import SmoothBadBound
import SmoothPartCells

/-! Partition a cutoff band into attained smooth-part classes and one exceptional set. -/

namespace A071324.PrimeShell

open Finset Filter A071324.Density
open scoped Topology

noncomputable def goodIndices (Y C : ℕ) (test : ℝ → Prop) : Finset ℕ := by
  classical
  exact (Icc 1 (Y^C)).filter (fun S => smoothPart Y S = S ∧ test (cutoff Y S))

theorem mem_goodIndices {Y C S : ℕ} {test : ℝ → Prop} :
    S ∈ goodIndices Y C test ↔ 1 ≤ S ∧ S ≤ Y^C ∧ smoothPart Y S = S ∧ test (cutoff Y S) := by
  classical
  simp only [goodIndices, mem_filter, mem_Icc, and_assoc]

theorem goodCells_disjoint (Y C : ℕ) (test : ℝ → Prop) :
    DisjointOnPos (goodIndices Y C test) (inValuationCell Y) := by
  intro S hS T hT hne n hn hSn hTn
  have heS := (smoothPart_eq_iff_cell hn (mem_goodIndices.mp hS).2.2.1).mpr hSn
  have heT := (smoothPart_eq_iff_cell hn (mem_goodIndices.mp hT).2.2.1).mpr hTn
  exact hne (heS.symm.trans heT)

theorem goodCells_cover_iff {Y C n : ℕ} {test : ℝ → Prop} (hn : 0 < n) :
    finiteUnion (goodIndices Y C test) (inValuationCell Y) n ↔
      test (cutoff Y n) ∧ smoothPart Y n ≤ Y^C := by
  have hcut : cutoff Y n = cutoff Y (smoothPart Y n) :=
    cutoff_congr fun _ hd hy => dvd_smoothPart_iff hd hy hn
  constructor
  · rintro ⟨S, hS, hcell⟩
    obtain ⟨_, hsmall, hfixed, ht⟩ := mem_goodIndices.mp hS
    have he := (smoothPart_eq_iff_cell hn hfixed).mpr hcell
    rw [hcut, he]
    exact ⟨ht, hsmall⟩
  · rintro ⟨ht, hsmall⟩
    have hfixed := smoothPart_idem Y n
    refine ⟨smoothPart Y n, mem_goodIndices.mpr ⟨smoothPart_pos Y n, hsmall, hfixed, ?_⟩,
      (smoothPart_eq_iff_cell hn hfixed).mp rfl⟩
    rwa [← hcut]

theorem goodCell_subset_band {Y C S n : ℕ} {test : ℝ → Prop} (hS : S ∈ goodIndices Y C test)
    (hn : 0 < n) (hc : inValuationCell Y S n) : test (cutoff Y n) :=
  ((goodCells_cover_iff hn).mp ⟨S, hS, hc⟩).1

theorem valuationCellModulus_pos (Y S : ℕ) : 0 < valuationCellModulus Y S :=
  prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _

theorem tendsto_freq_valuationCell (Y S : ℕ) :
    Tendsto (freq (inValuationCell Y S)) atTop
      (𝓝 (periodMean (inValuationCell Y S) (valuationCellModulus Y S))) :=
  tendsto_freq_periodic (valuationCellModulus_pos Y S) (inValuationCell_periodic Y S)

theorem sum_good_periodMeans_ge (Y C : ℕ) (test : ℝ → Prop) (hY : 2 ≤ Y) (hC : 0 < C) :
    periodMean (fun n => test (cutoff Y n)) Y.factorial - 4/(C : ℝ) ≤
      ∑ S ∈ goodIndices Y C test, periodMean (inValuationCell Y S) (valuationCellModulus Y S) := by
  let Bad (n : ℕ) : Prop := Y^C < smoothPart Y n
  apply sum_cell_density_ge_of_bad_bound (goodIndices Y C test) (inValuationCell Y)
    (fun S => periodMean (inValuationCell Y S) (valuationCellModulus Y S))
    (fun n => test (cutoff Y n)) Bad _ _ (goodCells_disjoint Y C test)
    (fun S _ => tendsto_freq_valuationCell Y S)
  · apply tendsto_freq_periodic (Nat.factorial_pos Y)
    intro n
    exact congrArg test (cutoff_periodic Y n)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simpa only [freq, tally, Bad] using smoothPart_bad_fraction_le Y C N hY hC hN
  · intro n hn htest
    by_cases hs : smoothPart Y n ≤ Y^C
    · exact Or.inl ((goodCells_cover_iff hn).mpr ⟨htest, hs⟩)
    · exact Or.inr (lt_of_not_ge hs)

end A071324.PrimeShell
