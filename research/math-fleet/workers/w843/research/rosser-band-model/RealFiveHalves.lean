import FiveHalves

namespace Fleet687.Rosser.HornerBound

/-- Real-power form, obtained from the integer square estimate with the
same canonical Jacobsthal function. -/
theorem real_five_halves (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    ∃ K : ℝ, 0<K ∧ ∀ x : ℕ, 2≤x → (Erdos687.Y x:ℝ) ≤ K*(x:ℝ)^(5/2:ℝ) := by
  obtain ⟨C,estimate⟩ := uniform_five_halves numbers
  let K : ℝ := (C:ℝ)+1
  have positive : 0<K := by dsimp [K]; positivity
  refine ⟨K,positive,fun x hx => ?_⟩
  have h : (Erdos687.Y x:ℝ)^2 ≤ (C:ℝ)*(x:ℝ)^5 := by exact_mod_cast estimate x hx
  have power : ((x:ℝ)^(5/2:ℝ))^2=(x:ℝ)^5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
    norm_num
  have ck : (C:ℝ)≤K^2 := by dsimp [K]; nlinarith only [sq_nonneg (C:ℝ),Nat.cast_nonneg C]
  have sq : (Erdos687.Y x:ℝ)^2 ≤ (K*(x:ℝ)^(5/2:ℝ))^2 := by
    rw [mul_pow,power]
    exact h.trans (mul_le_mul_of_nonneg_right ck (by positivity))
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp sq

/-- The same constant works uniformly for all real exponents ε≥3/2
in the near-linear formulation. Smaller positive ε remain separate. -/
theorem epsilon_at_least_three_halves
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    ∃ K : ℝ, 0<K ∧ ∀ ε : ℝ, 3/2≤ε → ∀ x : ℕ, 2≤x →
      (Erdos687.Y x:ℝ) ≤ K*(x:ℝ)^(1+ε) := by
  obtain ⟨K,positive,proved⟩ := real_five_halves numbers
  refine ⟨K,positive,fun ε he x hx => ?_⟩
  exact (proved x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤x by omega)) (by linarith)) positive.le)

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.real_five_halves
#print axioms Fleet687.Rosser.HornerBound.epsilon_at_least_three_halves
