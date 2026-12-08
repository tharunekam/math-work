import CoarseDerivativeMargins

namespace Fleet687.ClassicalPairs

private noncomputable def scale (T P a b : ℝ) := T^a * P^b

private theorem scale_mul {T P : ℝ} (t : 0 < T) (p : 0 < P) (a b c d : ℝ) :
    scale T P a b * scale T P c d = scale T P (a+c) (b+d) := by
  simp only [scale,Real.rpow_add t,Real.rpow_add p]
  ring

private theorem scale_pow {T P : ℝ} (t : 0 < T) (p : 0 < P) (a b : ℝ) (n : ℕ) :
    (scale T P a b)^n = scale T P (a*n) (b*n) := by
  simp only [scale,mul_pow,Real.rpow_mul_natCast t.le,Real.rpow_mul_natCast p.le]

/-- The fourth-derivative scales for the logarithm. A and B in the conclusion
are the geometric shift scale and the final normalized error, respectively. -/
theorem fourth_log_scales {T P : ℝ} (t1 : 1 ≤ T) (p1 : 1 ≤ P)
    (low : P ≤ T^((107:ℝ)/246)) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ B*Real.sqrt P ≤ 4*T^((27:ℝ)/164) ∧
      1/P ≤ A^4 ∧ (16*T/P^3)/(P*Real.sqrt (T/(4*P^4))) ≤ B^4*A^3 ∧
      (1/(P*Real.sqrt (T/(4*P^4))))*A^3 ≤ B^4 := by
  have t : 0 < T := by linarith
  have p : 0 < P := by linarith
  let A := scale T P (1/14) (-2/7)
  let V := scale T P (-1/14) (1/28)
  let B := 4*max A V
  have ap : 0 < A := mul_pos (Real.rpow_pos_of_pos t _) (Real.rpow_pos_of_pos p _)
  have vp : 0 < V := mul_pos (Real.rpow_pos_of_pos t _) (Real.rpow_pos_of_pos p _)
  have ma : 4*A ≤ B := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have mv : 4*V ≤ B := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have ss : Real.sqrt P = scale T P 0 (1/2) := by simp [scale,Real.sqrt_eq_rpow]
  have pm : P = scale T P 0 1 := by simp [scale]
  have roots : Real.sqrt (T/(4*P^4)) = Real.sqrt T/(2*P^2) := by
    rw [Real.sqrt_div t.le,show 4*P^4=(2*P^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have rt := Real.sqrt_pos.2 t
  have a7 : A^7 = Real.sqrt T/P^2 := by
    change (scale T P _ _)^7 = _
    rw [scale_pow t p]
    calc
      _ = scale T P (1/2) (-(2:ℝ)) := by norm_num
      _ = _ := by simp [scale,Real.rpow_neg p.le,Real.sqrt_eq_rpow,div_eq_mul_inv]
  have a3v4 : (P/Real.sqrt T)*A^3 = V^4 := by
    have eq : P/Real.sqrt T = scale T P (-(1/2)) 1 := by
      rw [scale,Real.rpow_neg t.le,← Real.sqrt_eq_rpow,Real.rpow_one]
      ring
    rw [eq]
    dsimp only [A,V]
    rw [scale_pow t p,scale_mul t p,scale_pow t p]
    norm_num
  refine ⟨A,B,ap,by linarith,?_,?_,?_,?_⟩
  · obtain ⟨lower,upper⟩ := fourth_derivative_range t1 p.le low
    have a : A*Real.sqrt P ≤ T^((27:ℝ)/164) := by
      rw [ss]
      dsimp only [A]
      rw [scale_mul t p]
      convert lower using 1 <;> norm_num [scale]
    have v : V*Real.sqrt P ≤ T^((27:ℝ)/164) := by
      rw [ss]
      dsimp only [V]
      rw [scale_mul t p]
      convert upper using 1 <;> norm_num [scale]
    dsimp only [B]
    rcases le_total A V with av | va
    · rw [max_eq_right av,mul_assoc]
      linarith
    · rw [max_eq_left va,mul_assoc]
      linarith
  · apply (div_le_iff₀ p).2
    have cap : P ≤ T^(2:ℝ) := low.trans (Real.rpow_le_rpow_of_exponent_le t1 (by norm_num))
    have dec := Real.rpow_le_rpow_of_nonpos p cap (by norm_num : -(1:ℝ)/7 ≤ 0)
    rw [← Real.rpow_mul t.le] at dec
    have power : A^4 * P = T^((2:ℝ)/7)*P^(-(1:ℝ)/7) := by
      change (scale T P _ _)^4*P = _
      conv_lhs => rhs; rw [pm]
      rw [scale_pow t p,scale_mul t p]
      norm_num [scale]
    rw [power]
    calc
      1 = T^((2:ℝ)/7)*T^(2*(-1/7:ℝ)) := by rw [←Real.rpow_add t]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left dec (by positivity)
  · have identity : (16*T/P^3)/(P*Real.sqrt (T/(4*P^4))) = 32*A^7 := by
      rw [roots,a7]
      have cancel : T/Real.sqrt T=Real.sqrt T := (div_eq_iff rt.ne').2 (by nlinarith [Real.sq_sqrt t.le])
      calc
        _ = 32*((T/Real.sqrt T)/P^2) := by field_simp [p.ne',rt.ne'] <;> ring
        _ = _ := by rw [cancel]
    rw [identity]
    calc
      32*A^7 ≤ (4*A)^4*A^3 := by nlinarith [pow_nonneg ap.le 7]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ma 4) (by positivity)
  · have identity : (1/(P*Real.sqrt (T/(4*P^4))))*A^3 = 2*V^4 := by
      rw [roots,← a3v4]
      field_simp [p.ne',rt.ne'] <;> ring
    rw [identity]
    calc
      2*V^4 ≤ (4*V)^4 := by nlinarith [pow_nonneg vp.le 4]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) mv 4

#print axioms fourth_log_scales
end Fleet687.ClassicalPairs
