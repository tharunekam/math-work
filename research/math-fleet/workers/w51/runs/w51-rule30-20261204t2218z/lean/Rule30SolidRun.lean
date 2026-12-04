import Rule30FiniteDeadline

/-! Closed-form test of the west inverse: a solid black center prefix forces
an alternating initial segment on its west, regardless of the entire east.
This rules out a solid black run through the first even depth beyond the
singleton's support. This is a special case, not the Rule 30 prize theorem. -/

namespace W51.SolidRun

theorem decode_black (e : ℕ → Bool) (d s : ℕ) :
    W51.WestInverse.decode (fun _ => true) e d s = decide (d % 2 = 0) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases d with
      | zero => simp [W51.WestInverse.decode]
      | succ k =>
        rw [W51.WestInverse.decode_two _ _ k s, ih (k + 1) (by omega) (s + 1),
            ih (k + 1) (by omega) s, ih k (by omega) s]
        by_cases even : k % 2 = 0
        · have odd' : (k + 1) % 2 ≠ 0 := by omega
          have even' : (k + 2) % 2 = 0 := by omega
          simp [even, odd', even']
        · have even' : (k + 1) % 2 = 0 := by omega
          have odd' : (k + 2) % 2 ≠ 0 := by omega
          simp [even, odd', even']

/-- In the true singleton orbit, a white center occurs by elapsed time d
whenever d is even and lies strictly beyond the age-N support. -/
theorem white_by_even_depth (N d : ℕ) (outside : N < d) (even : d % 2 = 0) :
    ∃ j ≤ d, Rule30.centerColumn (N + j) = false := by
  classical
  by_contra hn
  have hc : ∀ i ≤ d, true = Rule30.centerColumn (N + i) := by
    intro i hi
    cases h : Rule30.centerColumn (N + i) with
    | false => exact (hn ⟨i, hi, h⟩).elim
    | true => rfl
  have check := W51.WestInverse.window_test N d (fun _ => true)
    (fun u => Rule30.state (N + u) 1) hc (fun _ _ => rfl) d (Nat.le_refl d)
  rw [decode_black, W51.Rule30Strip.left_exterior N (-(d : ℤ)) (by omega)] at check
  simp [even] at check

/-- Explicit deadline: take the first even depth strictly greater than N. -/
theorem white_by_first_exterior_even (N : ℕ) :
    ∃ j ≤ 2 * (N / 2 + 1), Rule30.centerColumn (N + j) = false :=
  white_by_even_depth N _ (by omega) (by omega)

#print axioms white_by_first_exterior_even

end W51.SolidRun
