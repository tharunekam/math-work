import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1
import DensityTail
import IntegerWindow

/-! The zero-density estimate gives positive prime mass in a five-eighths window, followed by the registered integral power bound. -/

namespace Fleet687.ClassicalGap

open Filter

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

theorem positive_mass_and_prime :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^((5:ℝ)/8)/2 ≤ Chebyshev.psi ((n:ℝ)+(n:ℝ)^((5:ℝ)/8)) - Chebyshev.psi n ∧
      ∃ p : ℕ, p.Prime ∧ n < p ∧ ((p-n : ℕ):ℝ) ≤ (n:ℝ)^((5:ℝ)/8) := by
  exact È.w843_window (θ := 5/8) (by norm_num) (by norm_num) Ì.ao5
    ⟨133/50, by norm_num, É.w843_density_exact⟩ Â.ar6

theorem registered_gap : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1 := by
  refine ⟨1, ?_⟩
  filter_upwards [positive_mass_and_prime] with n hn
  obtain ⟨p, prime, above, short⟩ := hn.2
  refine ⟨p, prime, above, ?_⟩
  simpa only [one_pow, one_mul] using natural_power_bound (a := 5) (b := 8) (by decide) short

theorem registered_mass : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1 :=
  registered_mass_of_real_window (positive_mass_and_prime.mono fun _ hm => hm.1)

#print axioms registered_mass
#print axioms positive_mass_and_prime
#print axioms registered_gap

end Fleet687.ClassicalGap
