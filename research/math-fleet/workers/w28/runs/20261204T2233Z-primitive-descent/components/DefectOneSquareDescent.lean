import Mathlib

namespace MathFleet.W28

private theorem step_factor_not_dvd {n p : ℕ} (hn : 0 < n) (hp : p = 3 * n + 2) :
    ¬ p ∣ n := by
  intro h
  have hle := Nat.le_of_dvd hn h
  omega

/-- An actual defect-one solution carrying the square-power prime has a unique
    defect-one parent. Conversely every such parent and prime give that child. -/
theorem defect_one_square_descent_iff (m p : ℕ) (hp : p.Prime) :
    (4 * Nat.totient m = 3 * m + 1 ∧ p ∣ m ∧ 3 * m + 1 = (p - 1) ^ 2) ↔
    ∃! n : ℕ, 4 * Nat.totient n = 3 * n + 1 ∧ p = 3 * n + 2 ∧ m = n * p := by
  constructor
  · rintro ⟨hphi, hdiv, hsq⟩
    obtain ⟨n, hn⟩ := hdiv
    have hpstep : p = 3 * n + 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      have hpge := hp.two_le
      obtain ⟨t, ht⟩ : ∃ t : ℕ, p = t + 2 := ⟨p - 2, by omega⟩
      rw [hn, ht, show t + 2 - 1 = t + 1 by omega] at hsq
      rw [ht]
      nlinarith only [hsq]
    have hnpos : 0 < n := by
      by_contra hz
      have hnz : n = 0 := by omega
      simp [hn, hnz] at hphi
    have hnot := step_factor_not_dvd hnpos hpstep
    have hcancel : 4 * Nat.totient n = p - 1 := by
      apply Nat.eq_of_mul_eq_mul_left (n := p - 1) (by omega)
      calc
        (p - 1) * (4 * Nat.totient n) = 4 * Nat.totient m := by
          rw [hn, Nat.totient_mul_of_prime_of_not_dvd hp hnot]
          ring
        _ = (p - 1) ^ 2 := hphi.trans hsq
        _ = (p - 1) * (p - 1) := by ring
    refine ⟨n, ⟨by omega, hpstep, hn.trans (Nat.mul_comm p n)⟩, ?_⟩
    rintro n' ⟨_, hp', _⟩
    omega
  · rintro ⟨n, ⟨hparent, hpstep, hm⟩, _⟩
    have hnpos : 0 < n := by
      by_contra hz
      have hnz : n = 0 := by omega
      simp [hnz] at hparent
    have hnot := step_factor_not_dvd hnpos hpstep
    have hsub : p - 1 = 3 * n + 1 := by omega
    have hsq : 3 * m + 1 = (p - 1) ^ 2 := by
      rw [hm, hsub, hpstep]
      ring
    refine ⟨?_, ⟨n, hm.trans (Nat.mul_comm n p)⟩, hsq⟩
    calc
      4 * Nat.totient m = (p - 1) * (4 * Nat.totient n) := by
        rw [hm, Nat.mul_comm n p, Nat.totient_mul_of_prime_of_not_dvd hp hnot]
        ring
      _ = (p - 1) ^ 2 := by rw [hparent, hsub]; ring
      _ = 3 * m + 1 := hsq.symm

end MathFleet.W28
