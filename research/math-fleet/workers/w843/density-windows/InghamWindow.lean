import InghamInput
import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1

/-! Prime windows from the explicit density exponent in the canonical Ingham proof. -/

namespace Fleet687.Ingham

open Filter

/-- Both the Chebyshev mass and a prime are controlled in the stated real window. -/
def Window (θ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (n : ℝ)^θ / 2 ≤ Chebyshev.psi ((n : ℝ) + (n : ℝ)^θ) - Chebyshev.psi n ∧
    ∃ p : ℕ, p.Prime ∧ n < p ∧ ((p-n : ℕ) : ℝ) ≤ (n : ℝ)^θ

/-- The original fixed exponent is retained as a named theorem. -/
theorem density_twenty_nine_tenths : È.W843Density (29/10) :=
  É.w843_density_exact

/-- The zero-free region and explicit formula are proved in the canonical source. -/
theorem window_of_density {θ : ℝ} (half : 1/2 < θ) (cap : θ ≤ 2/3)
    (density : ∃ A : ℝ, 0 < 1 - max A 2 * (1-θ) ∧ È.W843Density A) : Window θ :=
  È.w843_window half cap Ì.ao5 density Â.ar6

/-- Uniformly for each fixed exponent in (19/29, 2/3], the original density estimate suffices. -/
theorem window_above_nineteen_twenty_ninths {θ : ℝ} (above : 19/29 < θ)
    (cap : θ ≤ 2/3) : Window θ := by
  apply window_of_density (by linarith) cap
  refine ⟨29/10, ?_, density_twenty_nine_tenths⟩
  rw [show max (29/10 : ℝ) 2 = 29/10 by norm_num]
  linarith

private theorem natural_power_bound {a b m n : ℕ} (hb : 0 < b)
    (bound : (m : ℝ) ≤ (n : ℝ)^((a : ℝ)/b)) : m^b ≤ n^a := by
  have cancel : (a : ℝ) / b * b = a :=
    div_mul_cancel₀ _ (by exact_mod_cast hb.ne')
  have power : ((n : ℝ)^((a : ℝ)/b))^b = (n : ℝ)^a := by
    calc
      _ = ((n : ℝ)^((a : ℝ)/b))^(b : ℝ) := (Real.rpow_natCast _ b).symm
      _ = (n : ℝ)^(((a : ℝ)/b)*(b : ℝ)) := (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
      _ = _ := by rw [cancel, Real.rpow_natCast]
  have raised := pow_le_pow_left₀ (Nat.cast_nonneg m) bound b
  rw [power] at raised
  exact_mod_cast raised

/-- An unconditional integer exponent strictly below two thirds. -/
theorem prime_gap_twenty_one_thirty_seconds :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ (p-n)^32 ≤ n^21 := by
  filter_upwards [window_above_nineteen_twenty_ninths
    (θ := 21/32) (by norm_num) (by norm_num)] with n hn
  obtain ⟨p, prime, above, bound⟩ := hn.2
  exact ⟨p, prime, above, natural_power_bound (a := 21) (b := 32) (by decide) bound⟩

/-- The registered five-eighths gap follows once the stronger density coefficient is supplied. -/
theorem registered_five_eighths_of_density
    (strong : ∃ A : ℝ, A < 8/3 ∧ È.W843Density A) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1 := by
  obtain ⟨A, below, density⟩ := strong
  have coefficient : max A 2 < 8/3 := max_lt below (by norm_num)
  have windows : Window (5/8) := window_of_density (by norm_num) (by norm_num)
    ⟨A, by linarith, density⟩
  refine ⟨1, ?_⟩
  filter_upwards [windows] with n hn
  obtain ⟨p, prime, above, bound⟩ := hn.2
  refine ⟨p, prime, above, ?_⟩
  simpa only [one_pow, one_mul] using natural_power_bound (a := 5) (b := 8) (by decide) bound

#print axioms density_twenty_nine_tenths
#print axioms window_of_density
#print axioms window_above_nineteen_twenty_ninths
#print axioms prime_gap_twenty_one_thirty_seconds
#print axioms registered_five_eighths_of_density

end Fleet687.Ingham
