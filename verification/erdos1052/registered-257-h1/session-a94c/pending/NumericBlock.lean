import CofactorArithmetic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Divisibility.Basic

namespace Level19Cofactor

def oddPart : ℕ := (257 ^ (2 ^ 19 : ℕ) + 1) / 2

-- Use the natural-power instance of the Init residue certificate in its hypothesis.
local infixr:80 " ^ₙ " => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

private theorem odd_part_arithmetic_at (x e : ℕ) (he : x ^ e ≠ 0)
    (hr : 257 ^ₙ (x ^ₙ e) % 196 = 193) :
    let b := 257 ^ (x ^ e)
    let q := (b + 1) / 2
    q.Coprime 2 ∧ 1 < q ∧ ¬257 ∣ q ∧ 49 ∣ 1 + q ∧ 2 * q = b + 1 := by
  have h := @Level19Numerics.half_data (257 ^ (x ^ e)) hr (dvd_pow_self 257 he)
  exact ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h.1), h.2⟩

private theorem odd_part_arithmetic :
    oddPart.Coprime 2 ∧ 1 < oddPart ∧ ¬ 257 ∣ oddPart ∧
      49 ∣ 1 + oddPart ∧ 2 * oddPart = 257 ^ (2 ^ 19 : ℕ) + 1 := by
  unfold oddPart
  exact odd_part_arithmetic_at 2 19 (by decide) Level19Numerics.residue

end Level19Cofactor
