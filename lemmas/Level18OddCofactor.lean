prelude
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Omega
import Init.Tactics

/-! Removing the fixed dyadic factor from a half-period congruence. -/
namespace Level18OddCofactor

theorem half_period_iff {h d t : Nat} (pos : 0 < h) (odd : t % 2 = 1) :
    (h*t) % (h*(2*d)) = h*d ↔ d ∣ t := by
  rw [Nat.mul_mod_mul_left]
  constructor
  · intro he
    have rem : t % (2*d) = d := Nat.mul_left_cancel pos he
    refine ⟨1 + 2*(t/(2*d)), ?_⟩
    calc
      t = t % (2*d) + (2*d)*(t/(2*d)) := (Nat.mod_add_div t (2*d)).symm
      _ = d*(1 + 2*(t/(2*d))) := by
        rw [rem, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 d, Nat.mul_assoc]
  · rintro ⟨u, rfl⟩
    have hu : u % 2 = 1 := by
      by_cases even : u % 2 = 0
      · rw [Nat.mul_mod, even, Nat.mul_zero] at odd
        contradiction
      · have lt := Nat.mod_lt u (by decide : 0 < 2)
        omega
    rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, hu, Nat.mul_one]

end Level18OddCofactor
