module
prelude
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.CubicRootLiminf
open Filter

/-- A positive integer cubic ratio bound gives the same real cube-root bound. -/
theorem ratio (k N p q : Nat) (np : 0 < N) (pp : 0 < p) (cap : p * k^3 ≤ q * N) :
    (k : ℝ) / (N : ℝ)^(1 / 3 : ℝ) ≤ ((q : ℝ) / p)^(1 / 3 : ℝ) := by
  have h : ((p * k^3 : Nat) : ℝ) ≤ ((q * N : Nat) : ℝ) := Nat.cast_le.mpr cap
  simp only [Nat.cast_mul, Nat.cast_pow] at h
  have pr : (0 : ℝ) < p := Nat.cast_pos.mpr pp
  have nr : (0 : ℝ) < N := Nat.cast_pos.mpr np
  have base : (k : ℝ)^3 ≤ (q : ℝ) / p * N := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ pr).2 (by simpa only [mul_comm ((k : ℝ)^3) (p : ℝ)] using h)
  have exp : (0 : ℝ) ≤ 1 / 3 := div_nonneg zero_le_one (Nat.cast_nonneg 3)
  have r := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k) 3) base exp
  have root : ((k : ℝ)^3)^(1 / 3 : ℝ) = k := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.pow_rpow_inv_natCast (n := 3) (x := (k : ℝ)) (Nat.cast_nonneg k) (by decide))
  rw [root, Real.mul_rpow (div_nonneg (Nat.cast_nonneg q) pr.le) nr.le] at r
  exact (div_le_iff₀ (Real.rpow_pos_of_pos nr _)).2 r

/-- Cofinal cubic count bounds imply a bound on the real liminf in Erdős 41. -/
theorem bound (count : Nat → Nat) (p q : Nat) (pp : 0 < p)
    (low : ∀ n, ∃ N, n ≤ N ∧ p * (count N)^3 < q * N) :
    Filter.atTop.liminf (fun N => (count N : ℝ) / (N : ℝ)^(1 / 3 : ℝ)) ≤
      ((q : ℝ) / p)^(1 / 3 : ℝ) := by
  refine Filter.liminf_le_of_frequently_le ?_ ?_
  · apply Filter.frequently_atTop.mpr
    intro n
    obtain ⟨N, le, strict⟩ := low (n + 1)
    exact ⟨N, Nat.le_of_lt le,
      ratio _ N p q (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) le) pp strict.le⟩
  · refine ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun N => ?_))⟩
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Erdos41.CubicRootLiminf
#print axioms Erdos41.CubicRootLiminf.ratio
#print axioms Erdos41.CubicRootLiminf.bound
