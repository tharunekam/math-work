module
prelude
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import ModThreeRigidity

/-! Parity of the two exceptional valuations in an ordinary successor.
The complementary factor is obtained by removing the full powers of 2 and 53. -/
public section

namespace SuccessorParity

/-- Remove the two exceptional prime powers from an integer. -/
def ordinaryPart (m : ℕ) : ℕ := ordCompl[53] (ordCompl[2] m)

theorem decompose (m : ℕ) :
    2 ^ m.factorization 2 * 53 ^ m.factorization 53 * ordinaryPart m = m := by
  have h53 : (ordCompl[2] m).factorization 53 = m.factorization 53 := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : (53 : ℕ) ≠ 2)]
  rw [Nat.mul_assoc, ← h53]
  change 2 ^ m.factorization 2 *
    (ordProj[53] (ordCompl[2] m) * ordCompl[53] (ordCompl[2] m)) = m
  rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

theorem ordinaryPart_dvd (m : ℕ) : ordinaryPart m ∣ m :=
  (Nat.ordCompl_dvd (ordCompl[2] m) 53).trans (Nat.ordCompl_dvd m 2)

theorem ordinaryPart_clean {m : ℕ} (hm : m ≠ 0) :
    ¬ 2 ∣ ordinaryPart m ∧ ¬ 53 ∣ ordinaryPart m := by
  constructor
  · exact fun h => Nat.not_dvd_ordCompl Nat.prime_two hm
      (h.trans (Nat.ordCompl_dvd (ordCompl[2] m) 53))
  · exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 53) (Nat.ordCompl_pos 2 hm).ne'

private theorem pow_two_residue (k : ℕ) :
    2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    split <;> rename_i h
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega)]

/-- A successor of a prime congruent to one modulo three has a complementary
factor congruent to two exactly when its two exceptional valuations sum to an
even integer. -/
theorem ordinaryPart_residue {p : ℕ} (hp : p % 3 = 1) :
    ordinaryPart (p + 1) % 3 =
      if ((p + 1).factorization 2 + (p + 1).factorization 53) % 2 = 0 then 2 else 1 := by
  let a := (p + 1).factorization 2
  let b := (p + 1).factorization 53
  have h53 : 53 ^ b ≡ 2 ^ b [MOD 3] := (show 53 ≡ 2 [MOD 3] by decide).pow b
  have coeff : 2 ^ a * 53 ^ b ≡ 2 ^ (a + b) [MOD 3] := by
    rw [Nat.pow_add]
    exact h53.mul_left _
  have prod := (coeff.mul_right (ordinaryPart (p + 1))).symm
  change 2 ^ (a + b) * ordinaryPart (p + 1) % 3 =
    2 ^ a * 53 ^ b * ordinaryPart (p + 1) % 3 at prod
  rw [show 2 ^ a * 53 ^ b * ordinaryPart (p + 1) = p + 1 from decompose _, Nat.mul_mod,
      pow_two_residue] at prod
  change ordinaryPart (p + 1) % 3 = if (a + b) % 2 = 0 then 2 else 1
  split <;> rename_i h
  · rw [if_pos h] at prod
    omega
  · rw [if_neg h] at prod
    omega

/-- An even sum of valuations forces a prime congruent to two modulo three
in the successor other than either exceptional prime. -/
theorem even_forces_prime {p : ℕ} (hp : p % 3 = 1)
    (he : ((p + 1).factorization 2 + (p + 1).factorization 53) % 2 = 0) :
    ∃ r : ℕ, r.Prime ∧ r ∣ p + 1 ∧ r ≠ 2 ∧ r ≠ 53 ∧ r % 3 = 2 := by
  have hres := ordinaryPart_residue hp
  rw [if_pos he] at hres
  obtain ⟨r, hr, hd, hmod⟩ := ModThreeRigidity.exists_prime_two hres
  have clean := ordinaryPart_clean (Nat.succ_ne_zero p)
  refine ⟨r, hr, hd.trans (ordinaryPart_dvd _), ?_, ?_, hmod⟩
  · rintro rfl
    exact clean.1 hd
  · rintro rfl
    exact clean.2 hd

/-- If every ordinary prime in a successor avoids the residue two modulo
three, the two exceptional valuations have opposite parity. -/
theorem odd_of_clean_successor {p : ℕ} (hp : p % 3 = 1)
    (clean : ∀ r : ℕ, r.Prime → r ∣ p + 1 → r ≠ 2 → r ≠ 53 → r % 3 ≠ 2) :
    ((p + 1).factorization 2 + (p + 1).factorization 53) % 2 = 1 := by
  by_contra hf
  obtain ⟨r, hr, hd, h2, h53, hmod⟩ := even_forces_prime hp (by omega)
  exact clean r hr hd h2 h53 hmod

end SuccessorParity
