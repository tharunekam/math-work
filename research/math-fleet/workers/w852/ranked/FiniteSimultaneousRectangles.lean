prelude
import Init.Classical
import Init.Data.List.Lemmas

/-! Successive selection of full subsets in finitely many pairs of columns. -/

namespace OrdinalRay

universe u v

def SeparatedColumns {X : Type u} (edge : X → X → Prop) (A B : X → Prop) : Prop :=
  ∀ x, A x → ∀ y, B y → ¬ edge x y

/-- Restrictions made later preserve exclusions already established. -/
theorem separated_columns_restrict {X : Type u} {edge : X → X → Prop}
    {A B A' B' : X → Prop} (apart : SeparatedColumns edge A B)
    (a : ∀ x, A' x → A x) (b : ∀ y, B' y → B y) : SeparatedColumns edge A' B' :=
  fun x hx y hy => apart x (a x hx) y (b y hy)

/-- A rectangle for two different columns extends to a restriction of the
whole family; any other column keeps its current full subset. -/
theorem restrict_two_columns {I : Type v} {X : Type u}
    (large : I → (X → Prop) → Prop) (edge : X → X → Prop)
    (D : I → X → Prop) (full : ∀ i, large i (D i))
    (i j : I) (ne : i ≠ j) (A B : X → Prop)
    (aFull : large i A) (bFull : large j B)
    (aSub : ∀ x, A x → D i x) (bSub : ∀ x, B x → D j x) (apart : SeparatedColumns edge A B) :
    ∃ E : I → X → Prop, (∀ k, large k (E k)) ∧
      (∀ k x, E k x → D k x) ∧ SeparatedColumns edge (E i) (E j) := by
  classical
  let E (k : I) := if k = i then A else if k = j then B else D k
  have ai : E i = A := by simp [E]
  have bj : E j = B := by simp [E, ne.symm]
  refine ⟨E, ?_, ?_, ?_⟩
  · intro k
    by_cases hi : k = i
    · cases hi
      exact ai.symm ▸ aFull
    · by_cases hj : k = j
      · cases hj
        exact bj.symm ▸ bFull
      · simpa only [E, if_neg hi, if_neg hj] using full k
  · intro k x
    by_cases hi : k = i
    · cases hi
      simpa only [ai] using aSub x
    · by_cases hj : k = j
      · cases hj
        simpa only [bj] using bSub x
      · simp only [E, if_neg hi, if_neg hj, imp_self]
  · simpa only [ai, bj] using apart

/-- A finite list of rectangle conditions can be imposed simultaneously on
one set of full subsets. The ambient graph can have edges within each column. -/
theorem finite_simultaneous_rectangles {I : Type v} {X : Type u}
    (large : I → (X → Prop) → Prop) (edge : X → X → Prop)
    (rectangle : ∀ i j, i ≠ j → ∀ A B, large i A → large j B →
      ∃ A' B', large i A' ∧ large j B' ∧
        (∀ x, A' x → A x) ∧ (∀ y, B' y → B y) ∧ SeparatedColumns edge A' B')
    (pairs : List (I × I)) (distinct : ∀ p, p ∈ pairs → p.1 ≠ p.2)
    (D : I → X → Prop) (full : ∀ i, large i (D i)) :
    ∃ E : I → X → Prop, (∀ i, large i (E i)) ∧ (∀ i x, E i x → D i x) ∧
      ∀ p, p ∈ pairs → SeparatedColumns edge (E p.1) (E p.2) := by
  induction pairs generalizing D with
  | nil => exact ⟨D, full, fun _ _ h => h, fun _ h => nomatch h⟩
  | cons p tail ih =>
    have ne := distinct p (.head _)
    obtain ⟨A, B, a, b, ba, bb, sep⟩ := rectangle p.1 p.2 ne _ _ (full _) (full _)
    obtain ⟨T, tFull, tSub, ts⟩ := restrict_two_columns large edge D full p.1 p.2 ne A B a b ba bb sep
    obtain ⟨E, eFull, eSub, es⟩ := ih (fun q h => distinct q (.tail _ h)) T tFull
    refine ⟨E, eFull, fun i x h => tSub i x (eSub i x h), ?_⟩
    intro q h
    cases h with
    | head => exact separated_columns_restrict ts (eSub _) (eSub _)
    | tail _ h => exact es q h

end OrdinalRay

#print axioms OrdinalRay.separated_columns_restrict
#print axioms OrdinalRay.restrict_two_columns
#print axioms OrdinalRay.finite_simultaneous_rectangles
