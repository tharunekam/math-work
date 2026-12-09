import BandRemoval
import Separation

/-! Connection between the finite arithmetic exclusion and the exact OEIS median
statement, with its original descending-divisor definition and strict threshold. -/

open Filter
open scoped Topology

namespace A071324

open Density PrimeShell

abbrev canonicalLevel (i : ℕ) : ℕ := i + 2

abbrev canonicalPeriod (i : ℕ) : ℕ := (canonicalLevel i).factorial

noncomputable def canonicalRadius (i : ℕ) : ℝ := 1 / (canonicalLevel i : ℝ)

noncomputable def canonicalCutoff (i n : ℕ) : ℝ := cutoff (canonicalLevel i) n

def canonicalBand (t : ℝ) (i n : ℕ) : Prop :=
  cutoffBand canonicalCutoff canonicalRadius t i n

noncomputable def canonicalBandMean (t : ℝ) (i : ℕ) : ℝ :=
  periodMean (canonicalBand t i) (canonicalPeriod i)

theorem canonicalLevel_pos (i : ℕ) : 0 < canonicalLevel i := by
  unfold canonicalLevel
  omega

theorem canonicalRadius_pos (i : ℕ) : 0 < canonicalRadius i := by
  unfold canonicalRadius
  exact div_pos zero_lt_one (by exact_mod_cast canonicalLevel_pos i)

theorem canonicalRadius_tendsto : Tendsto canonicalRadius atTop (𝓝 0) := by
  exact (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))

theorem canonicalCutoff_periodic (i : ℕ) :
    Function.Periodic (canonicalCutoff i) (canonicalPeriod i) :=
  cutoff_periodic (canonicalLevel i)

theorem canonicalCutoff_error (i n : ℕ) (hn : 0 < n) :
    |normalizedValue n - canonicalCutoff i n| ≤ canonicalRadius i :=
  cutoff_error (canonicalLevel_pos i) hn

theorem canonical_periodicApprox : PeriodicApprox normalizedValue := by
  intro ε hε
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp canonicalRadius_tendsto ε hε).exists
  have hr : canonicalRadius i < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (canonicalRadius_pos i)] using hi
  exact ⟨canonicalPeriod i, Nat.factorial_pos _, canonicalCutoff i, canonicalCutoff_periodic i,
    fun n hn => (canonicalCutoff_error i n hn).trans_lt hr⟩

/-- The outstanding, concrete arithmetic condition is the separated positive-density
subcell in each large band of the canonical reciprocal-divisor cutoff. -/
theorem median_of_canonical_bandExclusion
    (hx : BandExclusion normalizedValue canonicalBand canonicalBandMean) :
    MedianConjecture := by
  have hsmall : SmallBands normalizedValue :=
    smallBands_of_periodic_cutoff_exclusion normalizedValue canonicalCutoff canonicalRadius
      canonicalPeriod canonicalRadius_pos canonicalRadius_tendsto
      (fun i => Nat.factorial_pos _) canonicalCutoff_periodic canonicalCutoff_error hx
  obtain ⟨t, ht⟩ := median_of_periodicApprox_smallBands normalizedValue canonical_periodicApprox
    hsmall (1 / 2) 1 (by norm_num) (fun n hn => normalized_bounds hn)
  exact ⟨t, ht⟩

end A071324
