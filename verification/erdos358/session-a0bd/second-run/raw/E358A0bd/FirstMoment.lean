import PrimeBlockUpper
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A linear upper bound for the number of consecutive odd-prime blocks

Session `sess-20261211-2244-a0bd`.

The unchanged prime-prefix definitions and finite upper estimate are from
w9061630's first-moment development, verified in the released 0366 surrogate
chain. This argument combines that estimate with Mathlib's Chebyshev bound
and harmonic-sum bound. It preserves the original block cutoff and requires
no estimate for collisions. In particular, it does not prove registered H2.
-/

namespace Erdos358PrimeBlocks

open Filter Finset

/-- The original block count is at most eight times the sum cutoff once
the cutoff is sufficiently large. -/
theorem blocks_eventually_le_eight_mul :
    ∀ᶠ x : ℕ in atTop, (blocks x).card ≤ 8 * x := by
  classical
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨K, hK⟩ := exists_nat_gt (max R (Real.exp 1))
  have hKe : Real.exp 1 < (K : ℝ) :=
    lt_of_le_of_lt (le_max_right R (Real.exp 1)) hK
  have hKpos : 0 < K := by
    exact_mod_cast (Real.exp_pos 1).trans hKe
  let c : ℝ := Real.log 4 + 1
  have hc : 0 ≤ c :=
    add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one
  have hc4 : c ≤ 4 := by
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      norm_num at h
      exact h
    dsimp only [c]
    linarith
  refine eventually_atTop.mpr ⟨K * K + 1, fun x hx => ?_⟩
  let X := x - 1
  let N := X.sqrt
  have hKsq : K * K ≤ X := by
    dsimp only [X]
    omega
  have hKN : K ≤ N := Nat.le_sqrt.mpr hKsq
  have hNpos : 0 < N := hKpos.trans_le hKN
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNexp : Real.exp 1 ≤ (N : ℝ) :=
    hKe.le.trans (by exact_mod_cast hKN)
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNexp
    simpa only [Real.log_exp] using h
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN
  have hNsq : N * N ≤ X :=
    Nat.le_sqrt.mp (show N ≤ X.sqrt from le_rfl)
  have prime_bound (m : ℕ) (hm : N ≤ m) :
      (Nat.primeCounting m : ℝ) ≤ c * (m : ℝ) / Real.log (m : ℝ) := by
    have hKm : K ≤ m := hKN.trans hm
    have hmR : R ≤ (m : ℝ) :=
      (le_max_left R (Real.exp 1)).trans
        (hK.le.trans (by exact_mod_cast hKm))
    simpa only [Nat.floor_natCast, c] using hR (m : ℝ) hmR
  have summand_bound (j : ℕ) (hj : j ∈ Icc 1 N) :
      (Nat.primeCounting (X / j - (j - 1)) : ℝ) ≤
        (c * (X : ℝ) / Real.log (N : ℝ)) * (j : ℝ)⁻¹ := by
    obtain ⟨hjpos, hjN⟩ := mem_Icc.mp hj
    have hjposR : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast (show 0 < j from hjpos)
    let y := X / j
    have hNy : N ≤ y :=
      (Nat.le_div_iff_mul_le (show 0 < j from hjpos)).mpr
        ((Nat.mul_le_mul_left N hjN).trans hNsq)
    have hlogNy : Real.log (N : ℝ) ≤ Real.log (y : ℝ) :=
      Real.log_le_log hNposR (by exact_mod_cast hNy)
    have hyj : (y : ℝ) * (j : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self X j
    have hy : (y : ℝ) ≤ (X : ℝ) / (j : ℝ) :=
      (le_div_iff₀ hjposR).mpr hyj
    have hmono : Nat.primeCounting (X / j - (j - 1)) ≤ Nat.primeCounting y :=
      Nat.monotone_primeCounting (Nat.sub_le _ _)
    calc
      (Nat.primeCounting (X / j - (j - 1)) : ℝ) ≤
          (Nat.primeCounting y : ℝ) := by exact_mod_cast hmono
      _ ≤ c * (y : ℝ) / Real.log (y : ℝ) := prime_bound y hNy
      _ ≤ c * (y : ℝ) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg hc (Nat.cast_nonneg y)) hlogNpos hlogNy
      _ ≤ c * ((X : ℝ) / (j : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy hc) hlogNpos.le
      _ = (c * (X : ℝ) / Real.log (N : ℝ)) * (j : ℝ)⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
  have harmonic_bound :
      (∑ j ∈ Icc 1 N, (j : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log N
  have factor_nonneg : 0 ≤ c * (X : ℝ) / Real.log (N : ℝ) :=
    div_nonneg (mul_nonneg hc (Nat.cast_nonneg X)) hlogNpos.le
  have total_bound :
      (∑ j ∈ Icc 1 N, (Nat.primeCounting (X / j - (j - 1)) : ℝ)) ≤
        8 * (x : ℝ) := by
    calc
      (∑ j ∈ Icc 1 N, (Nat.primeCounting (X / j - (j - 1)) : ℝ)) ≤
          ∑ j ∈ Icc 1 N,
            (c * (X : ℝ) / Real.log (N : ℝ)) * (j : ℝ)⁻¹ :=
        sum_le_sum summand_bound
      _ = (c * (X : ℝ) / Real.log (N : ℝ)) *
          (∑ j ∈ Icc 1 N, (j : ℝ)⁻¹) := by rw [mul_sum]
      _ ≤ (c * (X : ℝ) / Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left harmonic_bound factor_nonneg
      _ ≤ (c * (X : ℝ) / Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) factor_nonneg
      _ = (2 * c) * (X : ℝ) := by
        field_simp [ne_of_gt hlogNpos]
        <;> ring
      _ ≤ 8 * (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)
      _ ≤ 8 * (x : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le x 1) (by norm_num)
  have upper_nat : (blocks x).card ≤
      ∑ j ∈ Icc 1 N, Nat.primeCounting (X / j - (j - 1)) :=
    card_le_prime_counting_sum x
  have upper_real : ((blocks x).card : ℝ) ≤
      ∑ j ∈ Icc 1 N, (Nat.primeCounting (X / j - (j - 1)) : ℝ) := by
    exact_mod_cast upper_nat
  exact_mod_cast upper_real.trans total_bound

end Erdos358PrimeBlocks
