import Init

namespace W102.TernaryFibreCap

abbrev Digit := Fin 3

def Agree (x y z u v w : Digit) : Prop :=
  x = u ∨ y = v ∨ z = w

def Near (x y z u v w : Digit) : Prop :=
  (x = u ∧ y = v) ∨ (x = u ∧ z = w) ∨ (y = v ∧ z = w)

def Four (x y z i : Digit) : Prop :=
  (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 1) ∨
  (x = i ∧ y = 0 ∧ z = 1) ∨ (x = i ∧ y = 1 ∧ z = 0)

instance (x y z u v w : Digit) : Decidable (Agree x y z u v w) := by
  unfold Agree
  infer_instance

instance (x y z u v w : Digit) : Decidable (Near x y z u v w) := by
  unfold Near
  infer_instance

instance (x y z i : Digit) : Decidable (Four x y z i) := by
  unfold Four
  infer_instance

private theorem sameFirst : ∀ i j : Digit, Agree i 0 1 j 1 0 → i = j := by
  decide

private theorem bothTypes : ∀ x y z i : Digit, i ≠ 0 →
    Agree x y z 0 0 0 → Agree x y z 0 1 1 →
    Agree x y z i 0 1 → Agree x y z i 1 0 → Four x y z i := by
  decide

private theorem leftType : ∀ x y z i : Digit, i ≠ 0 →
    Agree x y z 0 0 0 → Agree x y z 0 1 1 → Agree x y z i 0 1 →
    ¬ (x ≠ 0 ∧ y = 1 ∧ z = 0) → Near x y z 0 0 1 := by
  decide

private theorem rightType : ∀ x y z i : Digit, i ≠ 0 →
    Agree x y z 0 0 0 → Agree x y z 0 1 1 → Agree x y z i 1 0 →
    ¬ (x ≠ 0 ∧ y = 0 ∧ z = 1) → Near x y z 0 1 0 := by
  decide

private theorem neitherType : ∀ x y z : Digit,
    Agree x y z 0 0 0 → Agree x y z 0 1 1 →
    ¬ (x ≠ 0 ∧ y = 0 ∧ z = 1) → ¬ (x ≠ 0 ∧ y = 1 ∧ z = 0) → x = 0 := by
  decide

/-- A pairwise coordinate-intersecting ternary family containing 000 and 011 is confined to
a coordinate plane, one of two unit balls, or one explicit four-point configuration. -/
theorem normalized_intersecting_family
    (A : Digit → Digit → Digit → Prop)
    (h : ∀ x y z u v w, A x y z → A u v w → Agree x y z u v w)
    (h₀ : A 0 0 0) (h₁ : A 0 1 1) :
    (∀ x y z, A x y z → x = 0) ∨
    (∀ x y z, A x y z → Near x y z 0 0 1) ∨
    (∀ x y z, A x y z → Near x y z 0 1 0) ∨
    (∃ i : Digit, i ≠ 0 ∧ ∀ x y z, A x y z → Four x y z i) := by
  classical
  by_cases hl : ∃ i : Digit, i ≠ 0 ∧ A i 0 1
  · obtain ⟨i, hi, hL⟩ := hl
    by_cases hr : ∃ j : Digit, j ≠ 0 ∧ A j 1 0
    · obtain ⟨j, _, hR⟩ := hr
      have hij := sameFirst i j (h i 0 1 j 1 0 hL hR)
      subst j
      refine Or.inr (Or.inr (Or.inr ⟨i, hi, ?_⟩))
      intro x y z ha
      exact bothTypes x y z i hi (h x y z 0 0 0 ha h₀) (h x y z 0 1 1 ha h₁)
        (h x y z i 0 1 ha hL) (h x y z i 1 0 ha hR)
    · refine Or.inr (Or.inl ?_)
      intro x y z ha
      apply leftType x y z i hi (h x y z 0 0 0 ha h₀) (h x y z 0 1 1 ha h₁)
        (h x y z i 0 1 ha hL)
      intro bad
      obtain ⟨hx, hy, hz⟩ := bad
      subst y
      subst z
      exact hr ⟨x, hx, ha⟩
  · by_cases hr : ∃ i : Digit, i ≠ 0 ∧ A i 1 0
    · obtain ⟨i, hi, hR⟩ := hr
      refine Or.inr (Or.inr (Or.inl ?_))
      intro x y z ha
      apply rightType x y z i hi (h x y z 0 0 0 ha h₀) (h x y z 0 1 1 ha h₁)
        (h x y z i 1 0 ha hR)
      intro bad
      obtain ⟨hx, hy, hz⟩ := bad
      subst y
      subst z
      exact hl ⟨x, hx, ha⟩
    · refine Or.inl ?_
      intro x y z ha
      apply neitherType x y z (h x y z 0 0 0 ha h₀) (h x y z 0 1 1 ha h₁)
      · intro bad
        obtain ⟨hx, hy, hz⟩ := bad
        subst y
        subst z
        exact hl ⟨x, hx, ha⟩
      · intro bad
        obtain ⟨hx, hy, hz⟩ := bad
        subst y
        subst z
        exact hr ⟨x, hx, ha⟩

end W102.TernaryFibreCap

#print axioms W102.TernaryFibreCap.normalized_intersecting_family
