import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

namespace MathFleet.W101.Homothetic

/-- A bounded primitive domino family cannot supply every scale in a
sufficiently long prefix by disjoint squares or even by overlapping ones.
Here `a` is a primitive scale and `L` is the largest scale in its board. -/
theorem missingScale (B M : ℕ) (hB : 0 < B) (hM : 2 * B ≤ M) :
    ∃ p : ℕ, p.Prime ∧ p ≤ M ∧
      ∀ a t L : ℕ, a ≤ B → 2 ≤ L → t * L ≤ M → t * a ≠ p := by
  obtain ⟨p, hp, hn, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega)
  refine ⟨p, hp, by omega, ?_⟩
  intro a t L ha hL hfit heq
  have hd : a ∣ p := ⟨t, by simpa [Nat.mul_comm] using heq.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with ha1 | hap
  · subst a
    simp only [Nat.mul_one] at heq
    have htwo : t * 2 ≤ t * L := Nat.mul_le_mul_left t hL
    omega
  · omega

#print axioms missingScale
end MathFleet.W101.Homothetic
