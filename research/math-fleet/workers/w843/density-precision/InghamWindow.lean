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

/-- The log loss of one thousandth gives critical exponent 201/1000 and density coefficient 701/250. -/
theorem density_coefficient_701_over_250 : È.W843Density (701/250) :=
  É.w843_density_exact

/-- The zero-free region and explicit formula are proved in the canonical source. -/
theorem window_of_density {θ : ℝ} (half : 1/2 < θ) (cap : θ ≤ 2/3)
    (density : ∃ A : ℝ, 0 < 1 - max A 2 * (1-θ) ∧ È.W843Density A) : Window θ :=
  È.w843_window half cap Ì.ao5 density Â.ar6

/-- Uniformly for each fixed exponent in (451/701, 2/3], the tuned density estimate suffices. -/
theorem window_above_451_over_701 {θ : ℝ} (above : 451/701 < θ)
    (cap : θ ≤ 2/3) : Window θ := by
  apply window_of_density (by linarith) cap
  refine ⟨701/250, ?_, density_coefficient_701_over_250⟩
  rw [show max (701/250 : ℝ) 2 = 701/250 by norm_num]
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
theorem prime_gap_29_over_45 :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ (p-n)^45 ≤ n^29 := by
  filter_upwards [window_above_451_over_701
    (θ := 29/45) (by norm_num) (by norm_num)] with n hn
  obtain ⟨p, prime, above, bound⟩ := hn.2
  exact ⟨p, prime, above, natural_power_bound (a := 29) (b := 45) (by decide) bound⟩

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

/-- The critical-line exponent 4/25 reduces the density coefficient to 66/25. -/
theorem density_of_critical_four_twenty_fifths (h : É.W843CriticalFourTwentyFifths) :
    È.W843Density (66/25) := É.w843_density_of_critical h

/-- An explicit critical-line estimate implies the exact registered five-eighths gap. -/
theorem registered_five_eighths_of_critical_four_twenty_fifths
    (h : É.W843CriticalFourTwentyFifths) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1 :=
  registered_five_eighths_of_density ⟨66/25, by norm_num, density_of_critical_four_twenty_fifths h⟩

#print axioms density_coefficient_701_over_250
#print axioms window_of_density
#print axioms window_above_451_over_701
#print axioms prime_gap_29_over_45
#print axioms registered_five_eighths_of_density

#print axioms density_of_critical_four_twenty_fifths
#print axioms registered_five_eighths_of_critical_four_twenty_fifths

end Fleet687.Ingham
