import Init

namespace SmoothFourCore

/-- The four squares and five pairwise products excluded by the binary component. -/
def obstructions : List Nat :=
  [3^2, 2657^2, 2659^2, 3761^2, 3*2657, 3*2659, 3*3761, 2657*3761, 2659*3761]

abbrev Support (m : Nat) :=
  ∀ k : Nat, k ∣ m → k ≠ 1 → 3 ∣ k ∨ 2657 ∣ k ∨ 2659 ∣ k ∨ 3761 ∣ k

abbrev Avoids (m : Nat) := ∀ b ∈ obstructions, ¬ b ∣ m

private theorem extend {m a : Nat} (support : Support m) (ha : a ∣ m) :
    m = a ∨ a*3 ∣ m ∨ a*2657 ∣ m ∨ a*2659 ∣ m ∨ a*3761 ∣ m := by
  obtain ⟨k, eq⟩ := ha
  by_cases hk : k = 1
  · exact Or.inl (by simpa [hk] using eq)
  have kd : k ∣ m := eq ▸ Nat.dvd_mul_left k a
  rcases support k kd hk with h | h | h | h
  · exact Or.inr (Or.inl (eq ▸ Nat.mul_dvd_mul_left a h))
  · exact Or.inr (Or.inr (Or.inl (eq ▸ Nat.mul_dvd_mul_left a h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eq ▸ Nat.mul_dvd_mul_left a h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq ▸ Nat.mul_dvd_mul_left a h))))

private theorem blocked {d m : Nat} (avoid : Avoids m) (hd : d ∣ m)
    (test : obstructions.any (fun b => decide (b ∣ d)) = true) : False := by
  obtain ⟨b, hb, divides⟩ := List.any_eq_true.mp test
  exact avoid b hb (Nat.dvd_trans (of_decide_eq_true divides) hd)

/-- These are the only candidates when all prime divisors belong to the four-prime list. -/
theorem classify {m : Nat} (support : Support m) (avoid : Avoids m) :
    m ∈ ([1, 3, 2657, 2659, 3761, 2657 * 2659] : List Nat) := by
  have terminal : ∀ a ∈ ([3, 3761, 2657 * 2659] : List Nat), a ∣ m → m = a := by
    intro a h ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals
      rcases extend support ha with eq | hd | hd | hd | hd
      · exact eq
      all_goals exact (blocked avoid hd (by decide)).elim
  have mixed (hd : 2657 * 2659 ∣ m) : m = 2657 * 2659 :=
    terminal _ (by decide) hd
  rcases extend support (Nat.one_dvd m) with eq | d3 | d57 | d59 | d61
  · simp [eq]
  · simp [terminal 3 (by decide) d3]
  · rcases extend support (show 2657 ∣ m from d57) with e | a | a | a | a
    · simp [e]
    · exact (blocked avoid a (by decide)).elim
    · exact (blocked avoid a (by decide)).elim
    · simp [mixed a]
    · exact (blocked avoid a (by decide)).elim
  · rcases extend support (show 2659 ∣ m from d59) with e | a | a | a | a
    · simp [e]
    · exact (blocked avoid a (by decide)).elim
    · simp [mixed a]
    · exact (blocked avoid a (by decide)).elim
    · exact (blocked avoid a (by decide)).elim
  · simp [terminal 3761 (by decide) d61]

end SmoothFourCore
