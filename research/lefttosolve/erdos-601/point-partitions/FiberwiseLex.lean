prelude
import Init.Core

/-! Fiberwise embeddings of lexicographic products. -/

namespace OrdinalRay

universe u v w z

/-- Each source row may use a different inner embedding. The assembled map is
injective and reflects and preserves the lexicographic relation on all pairs. -/
theorem fiberwise_lex_embedding {I : Type u} {K : Type v} {X : Type w} {Y : Type z}
    (before : I → I → Prop) (before' : K → K → Prop)
    (inside : X → X → Prop) (inside' : Y → Y → Prop)
    (outer : I → K) (row : I → X → Y)
    (outerInj : ∀ i j, outer i = outer j → i = j)
    (rowInj : ∀ i x y, row i x = row i y → x = y)
    (outerRel : ∀ i j, before' (outer i) (outer j) ↔ before i j)
    (rowRel : ∀ i x y, inside' (row i x) (row i y) ↔ inside x y) :
    let f := fun p : I × X => (outer p.1, row p.1 p.2)
    (∀ p q, f p = f q → p = q) ∧
    ∀ p q, (before' (f p).1 (f q).1 ∨ (f p).1 = (f q).1 ∧ inside' (f p).2 (f q).2) ↔
      (before p.1 q.1 ∨ p.1 = q.1 ∧ inside p.2 q.2) := by
  let f (p : I × X) := (outer p.1, row p.1 p.2)
  have inj (p q : I × X) (eq : f p = f q) : p = q := by
    cases p with
    | mk i x =>
      cases q with
      | mk j y =>
        have ij : i = j := outerInj i j (congrArg Prod.fst eq)
        cases ij
        have xy : x = y := rowInj i x y (congrArg Prod.snd eq)
        exact congrArg (Prod.mk i) xy
  refine And.intro inj ?_
  intro p q
  cases p with
  | mk i x =>
    cases q with
    | mk j y =>
      have forward (h : before' (outer i) (outer j) ∨ outer i = outer j ∧ inside' (row i x) (row j y)) :
          before i j ∨ i = j ∧ inside x y := by
        cases h with
        | inl h => exact Or.inl ((outerRel i j).mp h)
        | inr h =>
          have ij := outerInj i j h.left
          cases ij
          exact Or.inr ⟨rfl, (rowRel i x y).mp h.right⟩
      refine Iff.intro forward ?_
      intro h
      cases h with
      | inl h => exact Or.inl ((outerRel i j).mpr h)
      | inr h =>
        cases h with
        | intro ij xy =>
          cases ij
          exact Or.inr ⟨rfl, (rowRel i x y).mpr xy⟩

end OrdinalRay

#print axioms OrdinalRay.fiberwise_lex_embedding
