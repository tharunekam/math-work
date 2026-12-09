import PrimeShell

/-! Logarithmic bounds for the part of a positive integer supported on small primes. -/

namespace A071324.PrimeShell

open Finset

private theorem div_le_factorization_factorial (N : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
  have hone : 1 ∈ Ico 1 (Nat.log p N + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  simpa only [pow_one] using
    (single_le_sum (f := fun j : ℕ => N / p ^ j) (fun _ _ => Nat.zero_le _) hone)

private theorem cast_div_le_twice_factorization (N : ℕ) {p : ℕ} (hp : Nat.Prime p)
    (hpn : p ≤ N) : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) := by
  have hq : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hpn)
  have hqp : p ≤ p * (N / p) := by simpa using Nat.mul_le_mul_left p hq
  have hrem := Nat.mod_lt N hp.pos
  have hsplit := Nat.mod_add_div N p
  have hdouble : N ≤ 2 * (N / p) * p := by nlinarith
  have hnat : N ≤ 2 * N.factorial.factorization p * p :=
    hdouble.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (div_le_factorization_factorial N hp)))
  apply (div_le_iff₀ (show 0 < (p : ℝ) by exact_mod_cast hp.pos)).mpr
  exact_mod_cast hnat

theorem prime_log_div_sum_le (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ primesBetween 0 N, Real.log (p : ℝ) / p) ≤ 2 * Real.log (N : ℝ) := by
  classical
  let v (p : ℕ) : ℝ := (N.factorial.factorization p : ℝ) * Real.log (p : ℝ)
  have hfac : (∑ p ∈ primesBetween 0 N, v p) ≤ Real.log (N.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization]
    change (∑ p ∈ primesBetween 0 N, v p) ≤ ∑ p ∈ N.factorial.primeFactors, v p
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, Nat.dvd_factorial hprime.pos (mem_Ioc.mp hmem).2, N.factorial_ne_zero⟩
    · intro p hp _
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hsum : (N : ℝ) * (∑ p ∈ primesBetween 0 N, Real.log (p : ℝ) / p) ≤
      2 * ∑ p ∈ primesBetween 0 N, v p := by
    simp only [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    have hfloor := cast_div_le_twice_factorization N hprime (mem_Ioc.mp hmem).2
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      (N : ℝ) * (Real.log (p : ℝ) / p) = ((N : ℝ) / p) * Real.log (p : ℝ) := by ring
      _ ≤ (2 * (N.factorial.factorization p : ℝ)) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hfloor hlog
      _ = 2 * v p := by dsimp [v]; ring
  have hlogfac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast N.factorial_pos)
    exact_mod_cast N.factorial_le_pow
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith [hsum, hfac, hlogfac]

def smoothPart (Y n : ℕ) : ℕ :=
  ∏ p ∈ primesBetween 0 Y, p ^ n.factorization p

noncomputable def smoothLog (Y n : ℕ) : ℝ :=
  ∑ p ∈ primesBetween 0 Y, (n.factorization p : ℝ) * Real.log (p : ℝ)

theorem log_smoothPart (Y n : ℕ) : Real.log (smoothPart Y n : ℝ) = smoothLog Y n := by
  unfold smoothPart smoothLog
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hprime := (mem_filter.mp hp).2
    exact_mod_cast (pow_ne_zero (n.factorization p) hprime.ne_zero)

private theorem sum_factorization_Icc (X p : ℕ) :
    (∑ n ∈ Icc 1 X, n.factorization p) = X.factorial.factorization p := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ X + 1), ih, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero X) X.factorial_ne_zero]
    simp [add_comm]

theorem sum_smoothLog_le (Y X : ℕ) (hY : 2 ≤ Y) :
    (∑ n ∈ Icc 1 X, smoothLog Y n) ≤ (X : ℝ) * (4 * Real.log (Y : ℝ)) := by
  classical
  unfold smoothLog
  rw [sum_comm]
  calc
    _ = ∑ p ∈ primesBetween 0 Y, (X.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply sum_congr rfl
      intro p _
      rw [← sum_mul, ← Nat.cast_sum, sum_factorization_Icc]
    _ ≤ ∑ p ∈ primesBetween 0 Y, (X : ℝ) * (2 * (Real.log (p : ℝ) / p)) := by
      apply sum_le_sum
      intro p hp
      have hprime := (mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      have hpp : 0 < (p : ℝ) := by linarith
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hprime.one_le]
        norm_num
      have hx : (X.factorial.factorization p : ℝ) ≤ (X : ℝ) / ((p : ℝ) - 1) := by
        calc
          _ ≤ ((X / (p - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.factorization_factorial_le_div_pred hprime X
          _ ≤ (X : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
          _ = _ := by rw [hsub]
      have hscale : (X : ℝ) / ((p : ℝ) - 1) ≤ 2 * (X : ℝ) / p := by
        apply (div_le_div_iff₀ hp1 hpp).mpr
        nlinarith [mul_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X) (sub_nonneg.mpr hp2)]
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      calc
        _ ≤ (2 * (X : ℝ) / p) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (hx.trans hscale) hlog
        _ = _ := by ring
    _ = (X : ℝ) * (2 * ∑ p ∈ primesBetween 0 Y, Real.log (p : ℝ) / p) := by
      simp only [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      linarith [prime_log_div_sum_le Y hY]

end A071324.PrimeShell
