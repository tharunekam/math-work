import Mathlib

/-! # Energy forced by lower bounds at geometric cutoffs -/

namespace Erdos1191Research

/-- Complete a square separately on every point of a block of size `3 D²`. -/
private theorem dyadic_block_energy (J : Finset ℕ) (b : ℕ → ℝ) (B D : ℝ)
    (hD : 0 < D) (hcard : (J.card : ℝ) = 3 * D ^ 2) :
    2 * B * (∑ j ∈ J, b j) ≤ 3 * D * (∑ j ∈ J, b j ^ 2) + D * B ^ 2 := by
  have hs : 6 * D * B * (∑ j ∈ J, b j) ≤
      9 * D ^ 2 * (∑ j ∈ J, b j ^ 2) + (J.card : ℝ) * B ^ 2 := by
    calc
      _ = ∑ j ∈ J, 6 * D * B * b j := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ J, (9 * D ^ 2 * b j ^ 2 + B ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith only [sq_nonneg (3 * D * b j - B)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hcard] at hs
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_left hbad (show 0 < 3 * D by positivity)
  nlinarith only [hbad', hs]

/-- Lower bounds on all geometric prefixes force an energy of at least
`(1 + p/3) B²`. Equality holds with `b 0 = B` and with value `B/(3·2^k)`
throughout each interval `[4^k, 4^(k+1))`. -/
theorem dyadic_prefix_energy_sharp (p : ℕ) (b : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ k ≤ p, B * (2 : ℝ) ^ k ≤ ∑ i ∈ Finset.range (4 ^ k), b i) :
    ((p : ℝ) + 3) * B ^ 2 ≤ 3 * ∑ i ∈ Finset.range (4 ^ p), b i ^ 2 := by
  let S (k : ℕ) := ∑ i ∈ Finset.range (4 ^ k), b i
  let E (k : ℕ) := ∑ i ∈ Finset.range (4 ^ k), b i ^ 2
  let D (k : ℕ) := (2 : ℝ) ^ k
  have hD (k : ℕ) : 0 < D k := by dsimp [D]; positivity
  have inv (k : ℕ) (hk : k ≤ p) :
      ((k : ℝ) + 1) * D k * B ^ 2 + 2 * B * S k ≤ 3 * D k * E k := by
    induction k with
    | zero =>
      have hzero : B ≤ b 0 := by simpa using hp 0 hk
      have hsign : 0 ≤ 3 * b 0 + B := by linarith only [hb 0, hB]
      simp only [S, E, D, pow_zero, Nat.cast_zero, zero_add, one_mul, mul_one, Finset.sum_range_one]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hzero) hsign]
    | succ k ih =>
      let J := Finset.Ico (4 ^ k : ℕ) (4 ^ (k + 1))
      have hend : (4 : ℕ) ^ k ≤ 4 ^ (k + 1) := by rw [pow_succ]; omega
      have hsize : J.card = 3 * 4 ^ k := by
        simp only [J, Nat.card_Ico, pow_succ]
        omega
      have hfour : (4 : ℝ) ^ k = D k ^ 2 := by
        calc
          (4 : ℝ) ^ k = ((2 : ℝ) * 2) ^ k := by norm_num
          _ = D k ^ 2 := by
            change ((2 : ℝ) * 2) ^ k = ((2 : ℝ) ^ k) ^ 2
            rw [mul_pow, sq]
      have hsizeR : (J.card : ℝ) = 3 * D k ^ 2 := by
        calc
          (J.card : ℝ) = 3 * (4 : ℝ) ^ k := by exact_mod_cast hsize
          _ = _ := by rw [hfour]
      have hblock := dyadic_block_energy J b B (D k) (hD k) hsizeR
      have hm : (∑ j ∈ J, b j) = S (k + 1) - S k := Finset.sum_Ico_eq_sub b hend
      have he : (∑ j ∈ J, b j ^ 2) = E (k + 1) - E k :=
        Finset.sum_Ico_eq_sub (fun j => b j ^ 2) hend
      rw [hm, he] at hblock
      have hnext : B * (D k * 2) ≤ S (k + 1) := by
        simpa only [D, S, pow_succ (2 : ℝ)] using hp (k + 1) hk
      have hmass := mul_le_mul_of_nonneg_left hnext hB
      have hprev := ih (by omega)
      have hpow : D (k + 1) = D k * 2 := pow_succ _ _
      rw [Nat.cast_succ, hpow]
      nlinarith only [hprev, hblock, hmass]
  have hterminal : B * D p ≤ S p := hp p le_rfl
  have hmass := mul_le_mul_of_nonneg_left hterminal hB
  have hlast := inv p le_rfl
  change ((p : ℝ) + 3) * B ^ 2 ≤ 3 * E p
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_left hbad (hD p)
  nlinarith only [hbad', hmass, hlast]

/-- The finite dyadic prefix bound in the form used by the Sidon bin estimate. -/
theorem dyadic_prefix_energy (p : ℕ) (b : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ k ≤ p, B * (2 : ℝ) ^ k ≤ ∑ i ∈ Finset.range (4 ^ k), b i) :
    ((p : ℝ) + 1) * B ^ 2 ≤ 3 * ∑ i ∈ Finset.range (4 ^ p), b i ^ 2 := by
  have h := dyadic_prefix_energy_sharp p b B hB hb hp
  nlinarith only [h, sq_nonneg B]

end Erdos1191Research
