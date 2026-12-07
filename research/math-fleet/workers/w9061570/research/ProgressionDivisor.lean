prelude
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

/-- The exact decimal numerator identity yields a first-order recurrence for every
integral quotient, including subsequences formed by multiplying the period. -/
theorem quotientProgression_recurrence {d A l u s : Nat} (hd : 0 < d)
    (q : Nat → Nat) (hq : ∀ t, d * q t = A * 10 ^ (l + u * t) + 1)
    (hs : d * s + 1 = 10 ^ u) (t : Nat) :
    q (t + 1) + s = 10 ^ u * q t := by
  apply Nat.eq_of_mul_eq_mul_left hd
  have hpow : 10 ^ (l + u * (t + 1)) =
      (10 : Nat) ^ (l + u * t) * 10 ^ u := by
    rw [← Nat.pow_add]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  calc
    d * (q (t + 1) + s) = (A * 10 ^ (l + u * t) + 1) * 10 ^ u := by
      rw [Nat.mul_add, hq (t+1), hpow]
      rw [← Nat.mul_assoc A, Nat.add_mul, Nat.one_mul]
      omega
    _ = d * (10 ^ u * q t) := by
      rw [Nat.mul_comm (10 ^ u) (q t), ← Nat.mul_assoc d, hq t]

/-- All members of a decimal quotient progression have a common divisor exactly
when it divides the initial quotient and the constant from the recurrence. -/
theorem commonDivisor_iff_first_and_step {B s m : Nat} (q : Nat → Nat)
    (hrec : ∀ t, q (t + 1) + s = B * q t) :
    (∀ t, m ∣ q t) ↔ m ∣ q 0 ∧ m ∣ s := by
  have hmul {v : Nat} (h : m ∣ v) : m ∣ B * v := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨B * k, by rw [← Nat.mul_assoc, Nat.mul_comm B m, Nat.mul_assoc]⟩
  constructor
  · intro h
    refine ⟨h 0, ?_⟩
    have hdiff := Nat.dvd_sub (hmul (h 0)) (h (0 + 1))
    simpa only [← hrec 0, Nat.add_sub_cancel_left] using hdiff
  · rintro ⟨hzero, hs⟩ t
    induction t with
    | zero => exact hzero
    | succ k ih =>
      have hdiff := Nat.dvd_sub (hmul ih) hs
      simpa only [← hrec k, Nat.add_sub_cancel] using hdiff

end OeisA67599Research
