import Mathlib

namespace W13PrimePowerHalfGap

-- Draft; no kernel receipt available in this execution.
theorem three_square_not_four (s : ℕ) : (3 * s ^ 2) % 5 ≠ 4 := by
  have hs : Nat.ModEq 5 s (s % 5) := by
    unfold Nat.ModEq
    simp
  have hm : Nat.ModEq 5 (3 * s ^ 2) (3 * (s % 5) ^ 2) :=
    (Nat.ModEq.refl 3).mul (hs.pow 2)
  change (3 * s ^ 2) % 5 = (3 * (s % 5) ^ 2) % 5 at hm
  rw [hm]
  have hlt : s % 5 < 5 := Nat.mod_lt _ (by decide)
  have h : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> simp [h]

theorem square_class_obstruction (s r n A : ℕ)
    (hr : r = 3 * s ^ 2) (hn : n = r + 2 * (A - 1))
    (hA : A % 5 = 4) (h5 : 5 ∣ n) : False := by
  have hn5 : n % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
  have hr5 : r % 5 = 4 := by omega
  exact three_square_not_four s (by simpa [hr] using hr5)

-- Exact transfer of a lower bound on the actual predecessor divisor count.
theorem predecessor_obstruction (r n q T lower : ℕ)
    (hq : q < r) (hqp : 0 < q) (hn : n + 2 = r + T)
    (hT : 2 ≤ T) (hl : lower ≤ (r - q).divisors.card)
    (hexcess : T + q < lower)
    (hgood : ∀ m : ℕ, 0 < m → m < n → m + m.divisors.card ≤ n + 2) : False := by
  have h := hgood (r - q) (by omega) (by omega)
  omega

theorem predecessor_not_strict (r q T lower : ℕ)
    (hq : q < r) (hqp : 0 < q) (hT : r.divisors.card = T)
    (hl : lower ≤ (r - q).divisors.card) (hbudget : T + q ≤ lower)
    (hstrict : ∀ m : ℕ, 0 < m → m < r → m + m.divisors.card < r + r.divisors.card) : False := by
  have h := hstrict (r - q) (by omega) (by omega)
  omega

#print axioms three_square_not_four
#print axioms square_class_obstruction
#print axioms predecessor_obstruction
#print axioms predecessor_not_strict

end W13PrimePowerHalfGap
