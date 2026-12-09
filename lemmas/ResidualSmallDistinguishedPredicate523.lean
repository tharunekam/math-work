module
public import ResidualSmallPrimePredicate523

/-! The labels of the three possible exceptional factors determine the
distinguished value. An ordinary value forces the exception to be one. -/

public section
namespace ResidualSmallDistinguishedPredicate523

theorem tag {a q : Nat} {P : Nat → Prop} (form : ∃ e b : Nat, (e=1 ∨ e=7 ∨ e=13 ∨ e=19) ∧ a=e*b ∧ 1<b ∧
      ∀ p : Nat, P p → p ∣ b → 523 ≤ p ∧ p % 6 = 1)
    (at₇ : 7 ∣ a → q=11) (at₁₃ : 13 ∣ a → q=683) (at₁₉ : 19 ∣ a → q=43691) :
    ∃ e b : Nat, (e=1 ∨ (e=7 ∧ q=11) ∨ (e=13 ∧ q=683) ∨ (e=19 ∧ q=43691)) ∧
      a=e*b ∧ 1<b ∧ ∀ p : Nat, P p → p ∣ b → 523 ≤ p ∧ p % 6 = 1 := by
  obtain ⟨e,b,he,split,gt,fac⟩ := form
  have de : e ∣ a := ⟨b,split⟩
  refine ⟨e,b,?_,split,gt,fac⟩
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl,at₇ de⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,at₁₃ de⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,at₁₉ de⟩))

theorem ordinary {a q : Nat} {P : Nat → Prop} (tagged : ∃ e b : Nat, (e=1 ∨ (e=7 ∧ q=11) ∨ (e=13 ∧ q=683) ∨ (e=19 ∧ q=43691)) ∧
      a=e*b ∧ 1<b ∧ ∀ p : Nat, P p → p ∣ b → 523 ≤ p ∧ p % 6 = 1)
    (ordinary : q ≠ 11 ∧ q ≠ 683 ∧ q ≠ 43691) :
    1 < a ∧ ∀ p : Nat, P p → p ∣ a → 523 ≤ p ∧ p % 6 = 1 := by
  obtain ⟨e,b,tag,split,gt,fac⟩ := tagged
  have one : e = 1 := by
    rcases tag with h | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact h
    · exact (ordinary.1 h).elim
    · exact (ordinary.2.1 h).elim
    · exact (ordinary.2.2 h).elim
  have ab : a=b := by simpa only [one, Nat.one_mul] using split
  exact ab ▸ ⟨gt,fac⟩

end ResidualSmallDistinguishedPredicate523
