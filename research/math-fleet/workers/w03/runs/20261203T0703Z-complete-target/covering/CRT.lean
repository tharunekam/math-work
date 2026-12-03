import Mathlib.Data.Int.ModEq

namespace OMA.Covering

def crtResidue (n m : ℕ) (a b : ℤ) : ℤ :=
  a + (n : ℤ) * Nat.gcdA n m * (b - a)

theorem crtCover {n m : ℕ} (cop : n.Coprime m) {a b z : ℤ}
    (ha : (n : ℤ) ∣ z - a) (hb : (m : ℤ) ∣ z - b) :
    ((n * m : ℕ) : ℤ) ∣ z - crtResidue n m a b := by
  have hInv : (n : ℤ) * Nat.gcdA n m ≡ 1 [ZMOD (m : ℤ)] := by
    simpa [cop.gcd_eq_one] using Int.gcd_a_modEq n m
  have hr₁ : crtResidue n m a b ≡ a [ZMOD (n : ℤ)] := by
    simp [crtResidue, mul_assoc]
  have hr₂ : crtResidue n m a b ≡ b [ZMOD (m : ℤ)] := by
    simpa [crtResidue] using (hInv.mul_right (b - a)).add_left a
  have h := (Int.modEq_and_modEq_iff_modEq_mul (m := (n : ℤ)) (n := (m : ℤ))
    (by simpa using cop)).mp ⟨hr₁.trans (Int.modEq_of_dvd ha), hr₂.trans (Int.modEq_of_dvd hb)⟩
  simpa using h.dvd

end OMA.Covering
