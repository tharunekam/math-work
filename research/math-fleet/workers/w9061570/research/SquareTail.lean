prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

/-- The concatenation equation at a terminal square forces an integral
discriminant square that depends on the preceding product and code. -/
theorem terminal_square_discriminant {F q C D : Nat}
    (h : F*q*q = 10*D*C + 10*q + 2) (hq : 5 ≤ F*q) :
    ∃ r : Nat, r*r = 25 + F*(10*D*C+2) := by
  let r := F*q-5
  have hr : F*q = r+5 := by dsimp [r]; omega
  have hq2 : (F*q)*(F*q) = F*(10*D*C+2) + 10*(F*q) := by
    calc
      (F*q)*(F*q) = F*(F*q*q) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = F*(10*D*C+2) + 10*(F*q) := by
        rw [h, show 10*D*C + 10*q + 2 = (10*D*C+2) + 10*q by omega, Nat.mul_add]
        simp only [Nat.mul_assoc, Nat.mul_comm]
  rw [hr] at hq2
  refine ⟨r, ?_⟩
  simp only [Nat.add_mul, Nat.mul_add] at hq2 ⊢
  omega

/-- If the largest odd prime is congruent to one modulo four, the
concatenated number has exactly two factors of two. -/
theorem terminal_square_four_mod_eight {n q F : Nat} (h : n = 40*F + 10*q + 2)
    (hq : q % 4 = 1) : n % 8 = 4 := by omega

/-- If that prime is congruent to three modulo four, the encoding is a
multiple of eight. -/
theorem terminal_square_zero_mod_eight {n q F : Nat} (h : n = 40*F + 10*q + 2)
    (hq : q % 4 = 3) : n % 8 = 0 := by omega

end OeisA67599Research
