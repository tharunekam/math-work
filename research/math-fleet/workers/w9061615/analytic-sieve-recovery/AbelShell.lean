import TenthArithmetic

/-! A finite Abel summation estimate for the reciprocal primes in (A,A²]. -/

namespace Fleet687.Bonferroni

open Real Finset MeasureTheory
open scoped Interval

private noncomputable def shellWeight (t : ℝ) : ℝ := (t * Real.log t)⁻¹
private noncomputable def shellRate (t : ℝ) : ℝ := (Real.log t + 1)/(t * Real.log t)^2
private noncomputable def shellPrimitive (t : ℝ) : ℝ := Real.log (Real.log t) - (Real.log t)⁻¹
private noncomputable def shellPrimitiveRate (t : ℝ) : ℝ := (Real.log t + 1)/(t * (Real.log t)^2)

private theorem shellWeight_hasDeriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt shellWeight (-shellRate t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have der := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).inv (mul_ne_zero ht0 hl)
  convert der using 1
  change -((Real.log t + 1)/(t * Real.log t)^2) =
    -(1 * Real.log t + t * t⁻¹)/(t * Real.log t)^2
  rw [mul_inv_cancel₀ ht0, one_mul]
  ring

private theorem shellPrimitive_hasDeriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt shellPrimitive (shellPrimitiveRate t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have der := ((Real.hasDerivAt_log hl).comp t (Real.hasDerivAt_log ht0)).sub
    ((Real.hasDerivAt_log ht0).inv hl)
  convert der using 1
  change (Real.log t + 1)/(t * (Real.log t)^2) =
    (Real.log t)⁻¹ * t⁻¹ - (-t⁻¹/(Real.log t)^2)
  field_simp
  ring

private theorem continuous_shellRate {A B : ℝ} (hA : 1 < A) :
    ContinuousOn shellRate (Set.Icc A B) := by
  intro t ht
  have ht1 : 1 < t := hA.trans_le ht.1
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  dsimp [shellRate]
  fun_prop

private theorem continuous_shellPrimitiveRate {A B : ℝ} (hA : 1 < A) :
    ContinuousOn shellPrimitiveRate (Set.Icc A B) := by
  intro t ht
  have ht1 : 1 < t := hA.trans_le ht.1
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  dsimp [shellPrimitiveRate]
  fun_prop

private noncomputable def shellMark (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

private theorem shellMark_total (t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, shellMark k) = Chebyshev.theta t := by
  simp only [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, shellMark]

private theorem reciprocal_sum_abel {A B : ℕ} (hA : 1 < A) (hab : A ≤ B) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p:ℝ)⁻¹) =
      shellWeight B * Chebyshev.theta B - shellWeight A * Chebyshev.theta A +
        ∫ t in (A:ℝ)..B, shellRate t * Chebyshev.theta t := by
  have ha : (1:ℝ) < A := by exact_mod_cast hA
  have hle : (A:ℝ) ≤ B := by exact_mod_cast hab
  have int : IntegrableOn (deriv shellWeight) (Set.Icc (A:ℝ) B) := by
    apply ContinuousOn.integrableOn_Icc
    exact (continuous_shellRate ha).neg.congr fun t ht =>
      (shellWeight_hasDeriv (ha.trans_le ht.1)).deriv
  have abel := sum_mul_eq_sub_sub_integral_mul' shellMark (f := shellWeight) hab
    (fun t ht => (shellWeight_hasDeriv (ha.trans_le ht.1)).differentiableAt) int
  have endSum (n : ℕ) : (∑ k ∈ Finset.Icc 0 n, shellMark k) = Chebyshev.theta n := by
    simpa only [Nat.floor_natCast] using shellMark_total n
  rw [endSum B, endSum A, ← intervalIntegral.integral_of_le hle] at abel
  simp_rw [shellMark_total] at abel
  have changeInt : (∫ t in (A:ℝ)..B, deriv shellWeight t * Chebyshev.theta t) =
      -(∫ t in (A:ℝ)..B, shellRate t * Chebyshev.theta t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    rw [(shellWeight_hasDeriv (ha.trans_le ht.1)).deriv, neg_mul]
  rw [changeInt, sub_neg_eq_add] at abel
  rw [← abel, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases prime : p.Prime
  · have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast prime.ne_zero
    have logp : Real.log (p:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast prime.one_lt)).ne'
    simp only [prime, if_true, shellMark, shellWeight]
    field_simp
  · simp [prime, shellMark]

private theorem reciprocal_sum_majorant {A B : ℕ} (C : ℝ)
    (hA : 1 < A) (hab : A ≤ B) (major : ∀ t : ℝ, (A:ℝ) ≤ t → Chebyshev.theta t ≤ C*t) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p:ℝ)⁻¹) ≤
      C * ((Real.log B)⁻¹ + shellPrimitive B - shellPrimitive A) := by
  have ha : (1:ℝ) < A := by exact_mod_cast hA
  have hle : (A:ℝ) ≤ B := by exact_mod_cast hab
  have hb : (1:ℝ) < B := ha.trans_le hle
  have intR : IntervalIntegrable (fun t => shellRate t * Chebyshev.theta t) volume (A:ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, ← integrableOn_Icc_iff_integrableOn_Ioc]
    simp_rw [← shellMark_total]
    exact integrableOn_mul_sum_Icc shellMark (Nat.cast_nonneg A) (continuous_shellRate ha).integrableOn_Icc
  have intP : IntervalIntegrable shellPrimitiveRate volume (A:ℝ) B := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact continuous_shellPrimitiveRate ha
  have ftc : (∫ t in (A:ℝ)..B, shellPrimitiveRate t) = shellPrimitive B - shellPrimitive A := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ intP
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact shellPrimitive_hasDeriv (ha.trans_le ht.1)
  have bound : (∫ t in (A:ℝ)..B, shellRate t * Chebyshev.theta t) ≤
      C * (shellPrimitive B - shellPrimitive A) := by
    rw [← ftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle intR (intP.const_mul _) ?_
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hl := Real.log_pos ht1
    have rate : 0 ≤ shellRate t := by dsimp [shellRate]; positivity
    calc
      shellRate t * Chebyshev.theta t ≤ shellRate t * (C * t) :=
        mul_le_mul_of_nonneg_left (major t ht.1) rate
      _ = C * shellPrimitiveRate t := by
        dsimp [shellRate, shellPrimitiveRate]
        field_simp [ht0.ne', hl.ne']
        ring
  have wA : 0 ≤ shellWeight A := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg A) (Real.log_pos ha).le)
  have wB : 0 ≤ shellWeight B := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg B) (Real.log_pos hb).le)
  have left := mul_nonneg wA (Chebyshev.theta_nonneg A)
  have right := mul_le_mul_of_nonneg_left (major B hle) wB
  have cancel : shellWeight B * (C * B) = C * (Real.log B)⁻¹ := by
    dsimp [shellWeight]
    field_simp [(show (B:ℝ) ≠ 0 by linarith), (Real.log_pos hb).ne']
  rw [cancel] at right
  rw [reciprocal_sum_abel hA hab]
  linarith

private theorem reciprocal_sum_bound {A B : ℕ} (hA : 1 < A) (hab : A ≤ B) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p:ℝ)⁻¹) ≤
      Real.log 4 * ((Real.log B)⁻¹ + shellPrimitive B - shellPrimitive A) := by
  apply reciprocal_sum_majorant (Real.log 4) hA hab
  intro t ht
  exact Chebyshev.theta_le_log4_mul_x ((Nat.cast_nonneg A).trans ht)

/-- Abel summation with an arbitrary upper endpoint inside the last dyadic block. -/
theorem reciprocal_truncated_shell {A X : ℕ} (hA : 1 < A) (hAX : A ≤ X) :
    (∑ p ∈ (Finset.Ioc A X).filter Nat.Prime, (p:ℝ)⁻¹) ≤
      Real.log 4 * (Real.log (Real.log X/Real.log A) + (Real.log A)⁻¹) := by
  have one : (1:ℝ) < A := by exact_mod_cast hA
  have more : (1:ℝ) < X := one.trans_le (by exact_mod_cast hAX)
  have bound := reciprocal_sum_bound hA hAX
  dsimp only [shellPrimitive] at bound
  rw [Real.log_div (Real.log_pos more).ne' (Real.log_pos one).ne']
  convert bound using 1 <;> ring

/-- Abel summation with an arbitrary upper endpoint inside the last dyadic block. -/
theorem reciprocal_shell_of_majorant {A X : ℕ} (C : ℝ) (hA : 1 < A) (hAX : A ≤ X)
    (major : ∀ t : ℝ, (A:ℝ) ≤ t → Chebyshev.theta t ≤ C*t) :
    (∑ p ∈ (Finset.Ioc A X).filter Nat.Prime, (p:ℝ)⁻¹) ≤
      C * (Real.log (Real.log X/Real.log A) + (Real.log A)⁻¹) := by
  have one : (1:ℝ) < A := by exact_mod_cast hA
  have more : (1:ℝ) < X := one.trans_le (by exact_mod_cast hAX)
  have bound := reciprocal_sum_majorant C hA hAX major
  dsimp only [shellPrimitive] at bound
  rw [Real.log_div (Real.log_pos more).ne' (Real.log_pos one).ne']
  convert bound using 1 <;> ring

/-- An effective bound on one block of the blockwise Brun sieve. -/
theorem reciprocal_square_shell {A : ℕ} (hA : 1 < A) :
    (∑ p ∈ (Finset.Ioc A (A^2)).filter Nat.Prime, (p:ℝ)⁻¹) ≤
      Real.log 4 * (Real.log 2 + 1 / Real.log A) := by
  have ha : (1:ℝ) < A := by exact_mod_cast hA
  have positive := Real.log_pos ha
  have sq : A ≤ A^2 := by
    calc A = A * 1 := (mul_one _).symm
         _ ≤ A * A := Nat.mul_le_mul_left A hA.le
         _ = A^2 := by ring
  have h := reciprocal_sum_bound hA sq
  have logarithm : Real.log ((A^2:ℕ):ℝ) = 2*Real.log A := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  dsimp only [shellPrimitive] at h
  rw [logarithm, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) positive.ne'] at h
  convert h using 1
  ring

theorem reciprocal_large_dyadic_shell (a : ℕ) (large : 128 ≤ a) :
    (∑ p ∈ (Finset.Ioc (2^a) ((2^a)^2)).filter Nat.Prime, (p:ℝ)⁻¹) ≤ 49/50 := by
  have two : 1 < 2^a := by
    cases a with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      have : 0 < 2^k := pow_pos (by decide) _
      omega
  have shell := reciprocal_square_shell two
  push_cast at shell
  exact shell.trans (large_shell_constant a large)

#print axioms reciprocal_shell_of_majorant
#print axioms reciprocal_truncated_shell
#print axioms reciprocal_square_shell
#print axioms reciprocal_large_dyadic_shell

end Fleet687.Bonferroni
