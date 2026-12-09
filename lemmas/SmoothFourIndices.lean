import Mathlib.Data.Nat.Prime.Defs

namespace SmoothFourIndices

/-- The four squares and five pairwise products excluded by the binary component. -/
def obstructions : List ℕ :=
  [3^2, 2657^2, 2659^2, 3761^2, 3*2657, 3*2659, 3*3761, 2657*3761, 2659*3761]

abbrev Support (m : ℕ) :=
  ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r = 2657 ∨ r = 2659 ∨ r = 3761

abbrev Avoids (m : ℕ) := ∀ b ∈ obstructions, ¬ b ∣ m

private theorem extend {m a : ℕ} (support : Support m) (ha : a ∣ m) :
    m = a ∨ a*3 ∣ m ∨ a*2657 ∣ m ∨ a*2659 ∣ m ∨ a*3761 ∣ m := by
  obtain ⟨k, eq⟩ := ha
  by_cases hk : k = 1
  · exact Or.inl (by simpa [hk] using eq)
  have kd : k ∣ m := eq ▸ dvd_mul_left k a
  have d := Nat.minFac_dvd k
  have mul : a * k.minFac ∣ m := eq ▸ Nat.mul_dvd_mul_left a d
  rcases support k.minFac (Nat.minFac_prime hk) (d.trans kd) with v | v | v | v
  · exact Or.inr (Or.inl (v ▸ mul))
  · exact Or.inr (Or.inr (Or.inl (v ▸ mul)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (v ▸ mul))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (v ▸ mul))))

private theorem blocked {d m : ℕ} (avoid : Avoids m) (hd : d ∣ m)
    (test : obstructions.any (fun b => decide (b ∣ d)) = true) : False := by
  obtain ⟨b, hb, divides⟩ := List.any_eq_true.mp test
  exact avoid b hb ((of_decide_eq_true divides).trans hd)

/-- These are the only candidates when all prime divisors belong to the four-prime list. -/
theorem classify {m : ℕ} (support : Support m) (avoid : Avoids m) :
    m ∈ ([1, 3, 2657, 2659, 3761, 2657 * 2659] : List ℕ) := by
  have terminal : ∀ a ∈ ([3, 3761, 2657 * 2659] : List ℕ), a ∣ m → m = a := by
    intro a h ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals
      rcases extend support ha with eq | hd | hd | hd | hd
      · exact eq
      all_goals exact (blocked avoid hd (by decide)).elim
  have mixed (hd : 2657 * 2659 ∣ m) : m = 2657 * 2659 :=
    terminal _ (by decide) hd
  rcases extend support (one_dvd m) with eq | d3 | d57 | d59 | d61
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

/-- The finite prime window gives these same six necessary alternatives for 4096-smooth m. -/
theorem smooth_cases {m : ℕ}
    (window : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ 4096 →
      r = 3 ∨ r = 2657 ∨ r = 2659 ∨ r = 3761)
    (smooth : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ 4096) (avoid : Avoids m) :
    m ∈ ([1, 3, 2657, 2659, 3761, 2657 * 2659] : List ℕ) :=
  classify (fun r hr hd => window r hr hd (smooth r hr hd)) avoid

end SmoothFourIndices
