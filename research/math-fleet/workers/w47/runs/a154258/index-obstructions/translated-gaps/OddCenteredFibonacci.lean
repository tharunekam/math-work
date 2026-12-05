import CenteredOrigin

namespace A154258.Gaps

/-- For an odd input, the admissible even shift has at least one odd Fibonacci
summand. Both indices are therefore nonzero, including after reflection. -/
theorem odd_input_indices_nonzero (s t : ℕ)
    (evenShift : (Nat.fib s + Nat.fib t ^ 2) % 2 = 0)
    (admissible : Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1) :
    0 < s ∧ 0 < t := by
  have ltT := Nat.mod_lt (Nat.fib t) (by decide : 0 < 2)
  have ltS := Nat.mod_lt (Nat.fib s) (by decide : 0 < 2)
  have sq : Nat.fib t ^ 2 % 2 = Nat.fib t % 2 := by
    rw [pow_two, Nat.mul_mod]
    rcases (show Nat.fib t % 2 = 0 ∨ Nat.fib t % 2 = 1 by omega) with h | h <;> simp [h]
  rw [Nat.add_mod, sq] at evenShift
  constructor
  · by_cases h : s = 0
    · have zero : Nat.fib s % 2 = 0 := by simp [h]
      omega
    · omega
  · by_cases h : t = 0
    · have zero : Nat.fib t % 2 = 0 := by simp [h]
      omega
    · omega

/-- The escape conditions are functions of the two summand values. The
duplication at indices one and two and both strict index bounds now follow
inside the theorem. -/
theorem centered_odd_fibonacci {g M : ℕ} (Q : ℕ → ℕ → Prop) (hg : 0 < g)
    (hM : 3*g ≤ M)
    (escape : ∀ b, ∃ s < 6*g, ∃ y, b ≤ y ∧ y < b+6*g ∧ Q (Nat.fib s) (Nat.fib y ^ 2))
    (left : ∀ s z, z ≤ M → Q (Nat.fib s) (Nat.fib (M-z) ^ 2) →
      Q (Nat.fib s) (Nat.fib z ^ 2))
    (right : ∀ s z, Q (Nat.fib s) (Nat.fib (M+z) ^ 2) →
      Q (Nat.fib s) (Nat.fib z ^ 2))
    (oddInput : ∀ s t, Q (Nat.fib s) (Nat.fib t ^ 2) →
      (Nat.fib s + Nat.fib t ^ 2) % 2 = 0 ∧
        (Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1)) :
    ∃ s, 1 < s ∧ ∃ t, 1 < t ∧
      Nat.fib s + Nat.fib t ^ 2 ≤ Nat.fib (6*g+1) ∧ Q (Nat.fib s) (Nat.fib t ^ 2) := by
  obtain ⟨s, hs, ws, t, ht, wt, ok⟩ :=
    centered_origin_of_nonzero (fun i j => Q (Nat.fib i) (Nat.fib j ^ 2))
      hg hM escape left right
      (fun i j h => odd_input_indices_nonzero i j (oddInput i j h).1 (oddInput i j h).2)
      (fun _ h => by simpa using h) (fun _ h => by simpa using h)
  exact ⟨s, hs, t, ht, centered_shift_bound hg ws wt, ok⟩

end A154258.Gaps

#print axioms A154258.Gaps.odd_input_indices_nonzero
#print axioms A154258.Gaps.centered_odd_fibonacci
