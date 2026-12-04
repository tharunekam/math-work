import Mathlib

/-! # Lifting a sum of two squares at a prime

For an odd prime and a nonzero residue, choose a pair of natural roots that
represents the residue while avoiding one prescribed lift modulo the prime square.
-/

namespace A308734Research

private theorem shifted_norm_distinct {p a b : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (ha : ¬ p ∣ a) : ¬ (a ^ 2 + b ^ 2 ≡ (a + p) ^ 2 + b ^ 2 [MOD p ^ 2]) := by
  intro h
  have hsum : (a ^ 2 + b ^ 2) + 0 ≡
      (a ^ 2 + b ^ 2) + p * (2 * a + p) [MOD p * p] := by
    rw [Nat.add_zero, show p * p = p ^ 2 by ring,
        show a ^ 2 + b ^ 2 + p * (2 * a + p) = (a + p) ^ 2 + b ^ 2 by ring]
    exact h
  have hcancel := Nat.ModEq.add_left_cancel' (a ^ 2 + b ^ 2) hsum
  have hmul : p * 0 ≡ p * (2 * a + p) [MOD p * p] := by simpa using hcancel
  have hmod : 0 ≡ 2 * a + p [MOD p] := Nat.ModEq.mul_left_cancel' hp.ne_zero hmul
  have hprod : p ∣ 2 * a := Nat.modEq_zero_iff_dvd.mp (Nat.modEq_add_modulus_iff.mp hmod).symm
  rcases hp.dvd_mul.mp hprod with ht | ht
  · have := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega
  · exact ha ht

private theorem lift_first_coordinate {p t a b : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (ha : ¬ p ∣ a) (h : a ^ 2 + b ^ 2 ≡ t [MOD p]) :
    ∃ x y : ℕ, (x ^ 2 + y ^ 2 ≡ t [MOD p]) ∧ ¬ (x ^ 2 + y ^ 2 ≡ t [MOD p ^ 2]) := by
  by_cases hold : a ^ 2 + b ^ 2 ≡ t [MOD p ^ 2]
  · refine ⟨a + p, b, ?_, ?_⟩
    · have ha' : a + p ≡ a [MOD p] :=
        (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl a)).symm
      exact ((ha'.pow 2).add_right (b ^ 2)).trans h
    · intro hnew
      exact shifted_norm_distinct hp h2 ha (hold.trans hnew.symm)
  · exact ⟨a, b, h, hold⟩

/-- A unit residue modulo an odd prime can be attained by an actual sum of
two natural squares while avoiding its specified class modulo the prime
square. This produces a residual divisible by the prime exactly once. -/
theorem prime_square_norm_lift {p t : ℕ} (hp : p.Prime) (h2 : 2 < p) (ht : ¬ p ∣ t) :
    ∃ x y : ℕ, (x ^ 2 + y ^ 2 ≡ t [MOD p]) ∧ ¬ (x ^ 2 + y ^ 2 ≡ t [MOD p ^ 2]) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, _, _, h⟩ := Nat.sq_add_sq_modEq p t
  by_cases ha : p ∣ a
  · by_cases hb : p ∣ b
    · exfalso
      apply ht
      apply Nat.modEq_zero_iff_dvd.mp
      have hz := ((Nat.modEq_zero_iff_dvd.mpr ha).pow 2).add
        ((Nat.modEq_zero_iff_dvd.mpr hb).pow 2)
      simpa using h.symm.trans hz
    · have hs : b ^ 2 + a ^ 2 ≡ t [MOD p] := by
        simpa only [Nat.add_comm] using h
      exact lift_first_coordinate hp h2 hb hs
  · exact lift_first_coordinate hp h2 ha h

end A308734Research
