/-! Kernel verification of the positive divisors of seven specific natural numbers. -/

namespace SevenDivisors

private def nonzeroRemainders (p : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => nonzeroRemainders p k && (p % (k + 2) != 0)

private theorem nonzeroAt {p i k : Nat} (h : nonzeroRemainders p k = true)
    (hi : i < k) : p % (i + 2) ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp [nonzeroRemainders] at h
    by_cases e : i = k
    · simpa only [e] using h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 12000 in
theorem divisor_iff {p : Nat}
    (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (d : Nat) : d ∣ p ↔ d = 1 ∨ d = p := by
  have positive : 0 < p := by omega
  have cert : nonzeroRemainders p (p - 2) = true := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  constructor
  · intro divides
    by_cases one : d = 1
    · exact Or.inl one
    by_cases whole : d = p
    · exact Or.inr whole
    have lo := Nat.pos_of_dvd_of_pos divides positive
    have hi := Nat.le_of_dvd positive divides
    have nozero := nonzeroAt (i := d - 2) cert (by omega)
    have recover : d - 2 + 2 = d := by omega
    rw [recover] at nozero
    exact (nozero (Nat.mod_eq_zero_of_dvd divides)).elim
  · intro h
    rcases h with rfl | rfl
    · exact Nat.one_dvd _
    · exact Nat.dvd_refl _

#print axioms SevenDivisors.divisor_iff

end SevenDivisors
