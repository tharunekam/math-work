import CanonicalPhases

/-!
A discrete curvature estimate from @carterleffen's existing canonical proof gives the
square-root-height bound on the entire large-scale range. The accepted mass closure already
contains `É.afg`. This specialization is the analytic estimate needed at the initial B step.
-/

namespace Fleet687.ClassicalPairs
open Finset

theorem sqrt_height_of_second_difference (φ : ℕ → ℝ) {a b : ℕ} (hab : a + 1 ≤ b)
    {N T A c : ℝ} (hN : 0 < N) (hT : 0 < T) (hA : 0 ≤ A) (hc : 0 < c)
    (hscale : Real.sqrt T ≤ N) (hNT : N ≤ T)
    (hcurve : ∀ n, a ≤ n → n + 2 ≤ b →
      c * T / N ^ 2 ≤ É.Ă φ (n+1) - É.Ă φ n)
    (hrange : É.Ă φ (b-1) - É.Ă φ a ≤ A * (T/N)) :
    ‖∑ n ∈ Icc a b, É.æ (φ n)‖ ≤
      ((A+2) * (6+4/Real.sqrt c)) * Real.sqrt T := by
  let u := T / N
  let v := N / Real.sqrt T
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hu : 1 ≤ u := (one_le_div hN).2 hNT
  have hv : 1 ≤ v := (one_le_div hsT).2 hscale
  have huv : u * v = Real.sqrt T := by
    calc
      u * v = T / Real.sqrt T := by
        dsimp [u, v]
        field_simp [hN.ne', hsT.ne'] <;> ring
      _ = Real.sqrt T := (div_eq_iff hsT.ne').2 (by nlinarith [Real.sq_sqrt hT.le])
  have hs : Real.sqrt (c*T/N^2) = Real.sqrt c * Real.sqrt T / N := by
    rw [Real.sqrt_div (mul_nonneg hc.le hT.le) (N^2), Real.sqrt_mul hc.le T, Real.sqrt_sq hN.le]
  have hinv : 4 / Real.sqrt (c*T/N^2) = (4 / Real.sqrt c) * v := by
    rw [hs]
    dsimp [v]
    field_simp [hN.ne', hsc.ne', hsT.ne'] <;> ring
  have left : É.Ă φ (b-1) - É.Ă φ a + 2 ≤ (A+2) * u := by
    change É.Ă φ (b-1) - É.Ă φ a ≤ A * u at hrange
    nlinarith
  have right : 6 + 4 / Real.sqrt (c*T/N^2) ≤ (6+4/Real.sqrt c) * v := by
    rw [hinv]
    nlinarith
  calc
    _ ≤ (É.Ă φ (b-1) - É.Ă φ a + 2) * (6 + 4 / Real.sqrt (c*T/N^2)) :=
      É.afg φ hab (by positivity) hcurve
    _ ≤ ((A+2)*u) * ((6+4/Real.sqrt c)*v) := by
      apply mul_le_mul left right (by positivity)
      exact mul_nonneg (by linarith) (by linarith)
    _ = ((A+2)*(6+4/Real.sqrt c)) * (u*v) := by ring
    _ = _ := by rw [huv]

/-- The first B step for the logarithmic phase, with one uniform constant on every dyadic interval. -/
theorem log_dyadic_half_half {P a b : ℕ} (hP : 1 ≤ P) (ha : P ≤ a) (hb : b ≤ 2*P)
    {T : ℝ} (hPT : (P:ℝ) ≤ T) :
    ‖∑ n ∈ Icc a b, É.æ (-É.Ý T n)‖ ≤ 42 * Real.sqrt T := by
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hPpos : 0 < (P:ℝ) := by linarith
  have hT : 0 < T := hPpos.trans_le hPT
  have hroot : 1 ≤ Real.sqrt T := by
    simpa using Real.sqrt_le_sqrt (hP1.trans hPT)
  have triangle : ‖∑ n ∈ Icc a b, É.æ (-É.Ý T n)‖ ≤ ((Icc a b).card : ℝ) := by
    simpa [É.Η] using norm_sum_le (Icc a b) (fun n ↦ É.æ (-É.Ý T n))
  by_cases hlen : a+1 ≤ b
  · by_cases hlarge : Real.sqrt T ≤ P
    · have curve : ∀ n, a ≤ n → n+2 ≤ b →
          (1/4:ℝ)*T/(P:ℝ)^2 ≤
            É.Ă (fun k ↦ -É.Ý T k) (n+1) - É.Ă (fun k ↦ -É.Ý T k) n := by
        intro n hn hn'
        have hnp : (n:ℝ)+1 ≤ 2*(P:ℝ) := by
          exact_mod_cast (show n+1 ≤ 2*P by omega)
        calc
          _ = T / (2*(P:ℝ))^2 := by field_simp [hPpos.ne'] <;> ring
          _ ≤ T / ((n:ℝ)+1)^2 := div_le_div_of_nonneg_left hT.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hnp 2)
          _ ≤ _ := É.ap2 hT.le (show 1 ≤ n by omega)
      have neg (n : ℕ) : É.Ă (fun k ↦ -É.Ý T k) n = -É.Ă (É.Ý T) n := by
        simp only [É.Ă]
        ring
      have hz : 0 ≤ T / (((b-1:ℕ):ℝ)+1) := div_nonneg hT.le (by positivity)
      have lower : 0 ≤ É.Ă (É.Ý T) (b-1) :=
        hz.trans (É.ᾗ hT.le (show 1 ≤ b-1 by omega)).1
      have upper := (É.ᾗ hT.le (show 1 ≤ a by omega)).2
      have hden : T/(a:ℝ) ≤ T/(P:ℝ) :=
        div_le_div_of_nonneg_left hT.le hPpos (by exact_mod_cast ha)
      have range : É.Ă (fun k ↦ -É.Ý T k) (b-1) - É.Ă (fun k ↦ -É.Ý T k) a ≤
          1*(T/(P:ℝ)) := by
        rw [neg, neg, one_mul]
        linarith
      have h := sqrt_height_of_second_difference (fun k ↦ -É.Ý T k) hlen
        hPpos hT (show 0 ≤ (1:ℝ) by norm_num) (show 0 < (1/4:ℝ) by norm_num)
        hlarge hPT curve range
      norm_num at h ⊢
      exact h
    · have hsmall : (P:ℝ) < Real.sqrt T := lt_of_not_ge hlarge
      have card : (Icc a b).card ≤ 3*P := by rw [Nat.card_Icc]; omega
      have hc : ((Icc a b).card:ℝ) ≤ 3*(P:ℝ) := by exact_mod_cast card
      linarith
  · have card : (Icc a b).card ≤ 1 := by rw [Nat.card_Icc]; omega
    have hc : ((Icc a b).card:ℝ) ≤ 1 := by exact_mod_cast card
    linarith

#print axioms sqrt_height_of_second_difference
#print axioms log_dyadic_half_half
end Fleet687.ClassicalPairs
