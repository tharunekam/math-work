import Mathlib

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace MathFleet.W28.FermatGap

private theorem modulus_prime : Nat.Prime 274177 := by norm_num

private theorem divides_sixth : (274177 : ℕ) ∣ 2 ^ (2 ^ 6 : ℕ) + 1 := by
  exact ⟨67280421310721, by norm_num⟩

private theorem cancel_three {d : ℕ} (h : 9 ∣ 3 * d) : 3 ∣ d := by
  omega

private theorem transfer {p d P H a : ℕ} (hp : Nat.Prime p)
    (hnine : 9 ∣ p - 1) (hcop : Nat.Coprime p 3) (hpP : p ∣ P)
    (hphi : Nat.totient d = 2 ^ a * H) (heq : P * H = 3 * d) : 3 ∣ d := by
  have hp3d : p ∣ 3 * d := by
    rw [← heq]
    exact Nat.dvd_mul_right_of_dvd hpP H
  have hpd : p ∣ d := hcop.dvd_of_dvd_mul_left hp3d
  have htot : 9 ∣ Nat.totient p := by rwa [Nat.totient_prime hp]
  have hphi9 : 9 ∣ Nat.totient d := dvd_trans htot (Nat.totient_dvd_of_dvd hpd)
  rw [hphi] at hphi9
  have ht : Nat.Coprime 9 (2 ^ a) := (show Nat.Coprime 9 2 by decide).pow_right a
  have hH : 9 ∣ H := ht.dvd_of_dvd_mul_left hphi9
  apply cancel_three
  rw [← heq]
  exact Nat.dvd_mul_left_of_dvd hH P

/-- An omitted sixth Fermat number rules out the cofinite equality at three quarters. -/
theorem cofinite_obstruction : ∀ (D P H a : ℕ), ¬ 3 ∣ D →
    (2 ^ (2 ^ 6 : ℕ) + 1 : ℕ) ∣ P →
    Nat.totient D = 2 ^ a * H → P * H ≠ 3 * D := by
  intro D P H a hthree hF hphi heq
  exact hthree (transfer (p := 274177) (d := D) (P := P) (H := H) (a := a)
    modulus_prime (by norm_num) (by decide) (dvd_trans divides_sixth hF) hphi heq)

end MathFleet.W28.FermatGap
