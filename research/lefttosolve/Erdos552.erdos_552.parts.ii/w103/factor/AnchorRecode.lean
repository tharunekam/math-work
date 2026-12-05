import FiniteRestore

namespace Ramsey552.AnchorRecode
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore

/-- The untouched component identifiers. Two optional old identifiers
represent the components incident to the restored vertex. -/
def Remaining {I : Type} (a b : Option I) := { i : I // some i ≠ a ∧ some i ≠ b }

def recode {I : Type} [DecidableEq I] (a b : Option I) (i : I) : Sum Bool (Remaining a b) :=
  if ha : some i = a then .inl false
  else if hb : some i = b then .inl true else .inr ⟨i,ha,hb⟩

private theorem recodeInj {I : Type} [DecidableEq I] (a b : Option I) (i j : I) :
    recode a b i = recode a b j ↔ i=j := by
  constructor
  · intro eq
    by_cases hi : some i=a <;> by_cases hj : some j=a <;>
      by_cases ki : some i=b <;> by_cases kj : some j=b <;>
      simp [recode,hi,hj,ki,kj] at eq <;> grind
  · intro eq; rw [eq]

private theorem classify {I : Type} [DecidableEq I] (a b : Option I) (i : I) :
    IsTouched (recode a b i) ↔ some i=a ∨ some i=b := by
  by_cases h : some i=a <;> by_cases g : some i=b <;>
    by_cases k : b=a <;> simp [recode,h,g,k,IsTouched] <;> grind

/-- The actual old component relation is preserved under the recoding. -/
def renamed {V I : Type} [DecidableEq I] {E : V → V → Prop} (P : Coding V I E)
    (a b : Option I) : Coding V (Sum Bool (Remaining a b)) E where
  owner := fun x => recode a b (P.owner x)
  correct := fun x y => (P.correct x y).trans (recodeInj a b _ _).symm

/-- From at most two genuine component representatives, produce valid
labels for the finite odd-count restoration theorem, including when the
representatives coincide or both slots are empty. -/
theorem labelsFromAnchors {V I : Type} [DecidableEq I] {E : V → V → Prop} {l : V → Prop}
    (P : Coding V I E) (rs : List V) (size : rs.length ≤ 2)
    (cover : ∀ x, Touched E l x ↔ ∃ r ∈ rs, Walk E r x) :
    ∃ a b : Option I, ∀ x, Touched E l x ↔ IsTouched ((renamed P a b).owner x) := by
  have step (a b : Option I) (h : ∀ x,
      (∃ r ∈ rs, Walk E r x) ↔ some (P.owner x)=a ∨ some (P.owner x)=b) :
      ∀ x, Touched E l x ↔ IsTouched ((renamed P a b).owner x) := by
    intro x
    exact (cover x).trans ((h x).trans (classify a b _).symm)
  cases rs with
  | nil => exact ⟨none,none, step none none (by simp)⟩
  | cons r rs =>
    cases rs with
    | nil =>
      refine ⟨some (P.owner r),none,step _ _ ?_⟩
      intro x
      simp [P.correct,eq_comm]
    | cons s rs =>
      cases rs with
      | nil =>
        refine ⟨some (P.owner r),some (P.owner s),step _ _ ?_⟩
        intro x
        simp [P.correct,eq_comm]
      | cons a as => simp at size

#print axioms renamed
#print axioms labelsFromAnchors
end Ramsey552.AnchorRecode
