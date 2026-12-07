import Stripe1680Layer0
import Stripe1680Layer1
import Stripe1680Layer2

namespace Erdos203Work.Stripe1680

open PeriodicDiagonal StripeCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- The full infinite vertical stripe, with a divisor that also divides the CRT modulus. -/
theorem full_rows (k t : ℕ) : Protected A m (2^k * 3^(1680*t)) := by
  let b : Fin 42 := ⟨k % 5040 / 120, by omega⟩
  let j : Fin 120 := ⟨k % 5040 % 120, Nat.mod_lt _ (by decide)⟩
  have hk : 120 * b.val + j.val + 5040 * (k / 5040) = k := by dsimp [b,j]; omega
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with h | h | h
  · have hh := layer0 b j (k / 5040) (t / 3)
    have hl : 0 + 5040 * (t / 3) = 1680 * t := by omega
    simpa only [hk, hl] using hh
  · have hh := layer1 b j (k / 5040) (t / 3)
    have hl : 1680 + 5040 * (t / 3) = 1680 * t := by omega
    simpa only [hk, hl] using hh
  · have hh := layer2 b j (k / 5040) (t / 3)
    have hl : 3360 + 5040 * (t / 3) = 1680 * t := by omega
    simpa only [hk, hl] using hh

theorem progression_mod_six (s : ℕ) : (m + A*s) % 6 = 1 := by
  have hA : A % 6 = 0 := by decide
  have hm : m % 6 = 1 := by decide
  rw [Nat.add_mod, Nat.mul_mod, hA, hm]
  simp

/-- Every multiplier in the certified progression satisfies the compositeness conclusion
on every multiple of the vertical exponent step. -/
theorem nonprime (s k t : ℕ) : ¬ Nat.Prime (2^k * 3^(1680*t) * (m + A*s) + 1) := by
  let C : ℕ := 2^k * 3^(1680*t)
  change ¬ Nat.Prime (C * (m + A*s) + 1)
  obtain ⟨p, hp, hle, hA, hseed⟩ := full_rows k t
  have hbase : p ∣ C*m+1 := hseed
  have hmore : p ∣ C*(A*s) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA s) C
  have hall : p ∣ C*(m+A*s)+1 := by
    rw [Nat.mul_add, add_right_comm (C*m) (C*(A*s)) 1]
    exact dvd_add hbase hmore
  have hc : 0 < C := by dsimp [C]; positivity
  have hmle : m+A*s ≤ C*(m+A*s) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (m+A*s) (show 1 ≤ C by omega)
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hall with hh | hh <;> omega

end Erdos203Work.Stripe1680
