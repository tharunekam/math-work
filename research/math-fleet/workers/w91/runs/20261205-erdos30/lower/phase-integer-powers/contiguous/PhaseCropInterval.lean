import PhaseCrops200To313
import FiniteSidonFamily
import Mathlib.Data.Nat.Sqrt

namespace W91.PhaseArchive.Crops

/-- The earlier 194 crops and the following 114 crops have adjacent size ranges. -/
theorem all_sizes (m : ℕ) (hl : 6 ≤ m) (hh : m ≤ 313) :
    m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by
  by_cases h : m ≤ 199
  · exact W91.FiniteSidonFamily.all_sizes m hl h
  · exact every_size m (by omega) hh

private theorem interval_mono {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc 1 a : Finset ℕ).maxSidonSubsetCard ≤ (Finset.Icc 1 b : Finset ℕ).maxSidonSubsetCard := by
  classical
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S hS
  obtain ⟨hpow, hs⟩ := Finset.mem_filter.mp hS
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hpow).trans ?_), hs⟩
  intro a ha
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp ha
  exact Finset.mem_Icc.mpr ⟨hl, hr.trans hab⟩

/-- The endpoint bound yields a ruler for each of the 97,944 interval lengths. -/
theorem all_intervals (N : ℕ) (hl : 20 ≤ N) (hh : N ≤ 97963) :
    (N+5).sqrt + 1 ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  have s0 : 5 ≤ (N+5).sqrt := Nat.le_sqrt'.2 (show 25 ≤ N+5 by omega)
  have s1 : (N+5).sqrt < 313 := Nat.sqrt_lt'.2 (show N+5 < 97969 by omega)
  have hfit : (((N+5).sqrt+1-1)^2-5) ≤ N := by
    rw [Nat.add_sub_cancel]
    have hsq := Nat.sqrt_le' (N+5)
    omega
  exact (all_sizes ((N+5).sqrt+1) (by omega) (by omega)).trans (interval_mono hfit)

end W91.PhaseArchive.Crops
