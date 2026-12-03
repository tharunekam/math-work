import OMAReductions.R_Erdos7_erdos_7_R3

-- Step Erdos7.erdos_7.R3.H4: hypothesis H4 of reduction Erdos7.erdos_7.R3
-- Credit: @tharunekam
-- H4 := let FiberData : ℕ → Prop := fun p =>     ∃ B : Finset (ℕ × ℤ), ∃ L : Fin p → Finset (ℕ × ℤ),       p.Prime ∧ 3 ≤ p ∧         (∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧         (∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧         (∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,           (∃ c ∈ B, (c.1 : ℤ) ∣ z - c.2) ∨             ∃ c ∈ L ξ, (c.1 : ℤ) ∣ z - c.2) ∧         (∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d) ∧         (∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d)   ∀ p : ℕ, FiberData p →     ∃ S : Finset ℕ, ∃ a : ℕ → ℤ,       (∀ d ∈ S, 1 < d ∧ Odd d) ∧         ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - a d

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H4 := by
  sorry
