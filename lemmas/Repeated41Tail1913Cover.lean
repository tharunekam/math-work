import Init

namespace Repeated41Tail1913Cover

/-- Exponents with an explicit forbidden successor or a duplicate ordinary supplier. -/
def exponents : List Nat :=
  [1531, 1537, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1697, 1699,
   1721, 1747, 1753, 1777, 1787, 1811, 1867, 1873, 1889, 1907, 1523,
   1553, 1667, 1723, 1801, 2003, 2113, 2131, 2161, 2179]

private def small : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]

private def covered (d : Nat) : Bool :=
  decide (d % 8 ≠ 1 ∧ d % 8 ≠ 3) || decide (d ∈ exponents) ||
    small.any (fun p => decide (d % p = 0))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem coverInterval : ∀ i : Fin 390, covered (1523+i.val) = true := by
  decide +kernel

private theorem small_bounds : small.all (fun p => decide (2 ≤ p ∧ p < 1523)) = true := by
  decide +kernel

/-- Extends the preceding lower bound using the complete new interval.
The finite cover also handles composite divisors of the half-exponent. -/
theorem divisor_lower {u : Nat}
    (prior : ∀ e, e ∣ u → 2 ≤ e → 1523 ≤ e)
    (classes : ∀ e, e ∣ u → e % 8 = 1 ∨ e % 8 = 3)
    (obstructions : ∀ e ∈ exponents, ¬ e ∣ u)
    {d : Nat} (divides : d ∣ u) (nontrivial : 2 ≤ d) : 1913 ≤ d := by
  have hlo := prior d divides nontrivial
  by_cases h : d < 1913
  · let i : Fin 390 := ⟨d-1523, by omega⟩
    have hc := coverInterval i
    have hi : 1523 + i.val = d := by dsimp [i]; omega
    rw [hi] at hc
    simp only [covered, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (bad | member) | multiple
    · rcases classes d divides with h1 | h3
      · exact (bad.1 h1).elim
      · exact (bad.2 h3).elim
    · exact (obstructions d member divides).elim
    · obtain ⟨p, hp, hm⟩ := List.any_eq_true.mp multiple
      obtain ⟨hp2, hpb⟩ := of_decide_eq_true (List.all_eq_true.mp small_bounds p hp)
      have hpd : p ∣ d := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hm)
      exact (Nat.not_lt_of_ge (prior p (Nat.dvd_trans hpd divides) hp2) hpb).elim
  · omega

theorem exponent_lower {a : Nat} (h : 2 ≤ a/2)
    (lower : ∀ d, d ∣ a/2 → 2 ≤ d → 1913 ≤ d) : 3826 ≤ a := by
  have bound := lower (a/2) (Nat.dvd_refl _) h
  omega

end Repeated41Tail1913Cover
