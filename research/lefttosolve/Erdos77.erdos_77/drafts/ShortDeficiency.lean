import ShortCore

namespace Erdos77ShortDeficiency

theorem add_le_mul_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ a * b + 1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-- If a rectangle clause has a local necessary condition at every pair,
one can paint so that every surviving clause is supported on dual-condition pairs. -/
theorem dual_charge {P : Type*} (F : Bool → (P → Prop) → Prop)
    (A : Bool → P → Prop)
    (h : ∀ c K, F c K → ∀ p, K p → A c p) :
    ∃ paint : P → Bool, ∀ c K, F c K →
      (∀ p, K p → paint p = c) →
      ∀ p, K p → A false p ∧ A true p := by
  classical
  refine ⟨fun p => if A false p then true else false, ?_⟩
  intro c K hK hm p hp
  have hA := h c K hK p hp
  have hc := hm p hp
  cases c
  · simp [hA] at hc
  · by_cases hf : A false p
    · exact ⟨hf, hA⟩
    · simp [hf] at hc

/-- Paint each selected row by its deficient color. All nonempty clauses
on those rows with the specified local necessary condition are killed. -/
theorem deficient_rows_safe {E W : Type*}
    (F : Bool → (E × W → Prop) → Prop)
    (A : Bool → E × W → Prop) (S : E → Prop) (color : E → Bool)
    (h : ∀ c K, F c K → ∀ p, K p → A c p)
    (hmissing : ∀ e, S e → ∀ w, ¬ A (color e) (e,w)) :
    ∀ c K, F c K → (∃ p, K p) →
      (∀ p, K p → S p.1) →
      ¬ (∀ p, K p → color p.1 = c) := by
  intro c K hK hne hrows hm
  obtain ⟨⟨e,w⟩,hp⟩ := hne
  apply hmissing e (hrows (e,w) hp) w
  rw [hm (e,w) hp]
  exact h c K hK (e,w) hp

end Erdos77ShortDeficiency

#print axioms Erdos77ShortDeficiency.add_le_mul_add_one
#print axioms Erdos77ShortDeficiency.dual_charge
#print axioms Erdos77ShortDeficiency.deficient_rows_safe
