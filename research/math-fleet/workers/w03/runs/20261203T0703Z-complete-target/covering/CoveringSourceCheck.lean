import Cover

namespace OMA.CoveringSourceCheck

def H4 : Prop :=
  let FiberData : ℕ → Prop := fun p =>
    ∃ B : Finset (ℕ × ℤ), ∃ L : Fin p → Finset (ℕ × ℤ),
      p.Prime ∧ 3 ≤ p ∧
        (∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,
          (∃ c ∈ B, (c.1 : ℤ) ∣ z - c.2) ∨
            ∃ c ∈ L ξ, (c.1 : ℤ) ∣ z - c.2) ∧
        (∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d) ∧
        (∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d)
  ∀ p : ℕ, FiberData p →
    ∃ S : Finset ℕ, ∃ a : ℕ → ℤ,
      (∀ d ∈ S, 1 < d ∧ Odd d) ∧
        ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - a d

theorem checked : H4 := by
  intro p fiber
  obtain ⟨B, L, hp, hp3, hb, hl, cover, ub, ul⟩ := fiber
  exact OMA.Covering.finiteCover B L hp hp3 hb hl cover ub ul

example : _root_.OMA.CoveringSourceCheck.H4 := _root_.OMA.CoveringSourceCheck.checked
#print axioms _root_.OMA.CoveringSourceCheck.checked

end OMA.CoveringSourceCheck
