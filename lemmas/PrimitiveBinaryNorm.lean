import Init

namespace PrimitiveSelector

private theorem scaleBinaryNorm (q a b : Nat) :
    (q * a) ^ 2 + (q * b) ^ 2 = q ^ 2 * (a ^ 2 + b ^ 2) := by
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_add]

/-- For a modulus that divides both coordinates whenever it divides their
sum of squares, an odd power dividing a binary norm forces the next power. -/
theorem binaryNormEvenStep {q : Nat} (hq : 1 < q)
    (anisotropic : ∀ a b : Nat, q ∣ a ^ 2 + b ^ 2 → q ∣ a ∧ q ∣ b)
    (k x y : Nat) (h : q ^ (2 * k + 1) ∣ x ^ 2 + y ^ 2) :
    q ^ (2 * k + 2) ∣ x ^ 2 + y ^ 2 := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := anisotropic x y (by simpa using h)
    simpa only [Nat.mul_zero, Nat.zero_add, scaleBinaryNorm] using
      (Nat.dvd_mul_right (q ^ 2) (a ^ 2 + b ^ 2))
  | succ k ih =>
    have first : q ∣ q ^ (2 * (k + 1) + 1) := by
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := anisotropic x y (Nat.dvd_trans first h)
    have splitPower (j : Nat) :
        q ^ (2 * (k + 1) + j) = q ^ 2 * q ^ (2 * k + j) := by
      rw [← Nat.pow_add]
      congr 1 <;> omega
    rw [splitPower 1, scaleBinaryNorm] at h
    rw [splitPower 2, scaleBinaryNorm]
    have positive : 0 < q ^ 2 := Nat.pow_pos (by omega)
    exact Nat.mul_dvd_mul_left _ (ih a b (Nat.dvd_of_mul_dvd_mul_left positive h))

/-- A natural number with exact odd valuation at such a modulus admits no
representation as the sum of two natural squares. -/
theorem oddExactExcludesBinaryNorm {q k m : Nat} (hq : 1 < q)
    (anisotropic : ∀ a b : Nat, q ∣ a ^ 2 + b ^ 2 → q ∣ a ∧ q ∣ b)
    (oddPower : q ^ (2 * k + 1) ∣ m) (nextPower : ¬ q ^ (2 * k + 2) ∣ m) :
    ∀ x y : Nat, m ≠ x ^ 2 + y ^ 2 := by
  intro x y equality
  subst m
  exact nextPower (binaryNormEvenStep hq anisotropic k x y oddPower)

end PrimitiveSelector
