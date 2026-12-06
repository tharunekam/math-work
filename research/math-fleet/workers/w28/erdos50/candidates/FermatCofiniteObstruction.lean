import Mathlib

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace MathFleet.W28.FermatGap

/-- An omitted sixth Fermat number rules out the cofinite equality at three quarters. -/
theorem cofinite_obstruction : ∀ (D P H a : ℕ), ¬ 3 ∣ D →
    (2 ^ (2 ^ 6 : ℕ) + 1 : ℕ) ∣ P →
    Nat.totient D = 2 ^ a * H → P * H ≠ 3 * D := by
  intro D P H a hthree hF hphi heq
  have hp : Nat.Prime 274177 := by norm_num
  have hpF : (274177 : ℕ) ∣ 2 ^ (2 ^ 6 : ℕ) + 1 := by
    exact ⟨67280421310721, by norm_num⟩
  have hpP : 274177 ∣ P := dvd_trans hpF hF
  have hp3D : 274177 ∣ 3 * D := heq ▸ Nat.dvd_mul_right_of_dvd hpP H
  have hcop : Nat.Coprime 274177 3 := by decide
  have hpD : 274177 ∣ D := hcop.dvd_of_dvd_mul_left hp3D
  have hnine : 9 ∣ Nat.totient 274177 := by
    rw [Nat.totient_prime hp]
    norm_num
  have hphi9 := dvd_trans hnine (Nat.totient_dvd_of_dvd hpD)
  rw [hphi] at hphi9
  have ht : Nat.Coprime 9 (2 ^ a) := (show Nat.Coprime 9 2 by decide).pow_right a
  have hH : 9 ∣ H := ht.dvd_of_dvd_mul_left hphi9
  have hprod : 9 ∣ P * H := Nat.dvd_mul_left_of_dvd hH P
  rw [heq] at hprod
  exact hthree (by omega)

end MathFleet.W28.FermatGap
