import Mathlib

namespace Erdos165.TwinCompletion

def completionRel {V : Type*} {t : ℕ} (E : V → V → Prop) (P : V → Prop) :
    Sum V (Fin t) → Sum V (Fin t) → Prop
  | .inl x, .inl y => E x y
  | .inl x, .inr _ => P x
  | .inr _, .inl y => P y
  | .inr _, .inr _ => False

/-- Adding a class of independent twins over an independent port creates
no triangle. This includes the empty class. -/
theorem completion_triangleFree {V : Type*} (t : ℕ)
    (E : V → V → Prop) (P : V → Prop)
    (hE : ∀ x y z, ¬ (E x y ∧ E y z ∧ E z x))
    (hP : ∀ x y, P x → P y → ¬ E x y) :
    ∀ x y z : Sum V (Fin t), ¬ (completionRel E P x y ∧
      completionRel E P y z ∧ completionRel E P z x) := by
  intro x y z
  rintro ⟨hxy, hyz, hzx⟩
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [completionRel] at hxy hyz hzx
  all_goals first
    | exact hE _ _ _ ⟨hxy, hyz, hzx⟩
    | exact hP _ _ hzx hyz hxy
    | exact hP _ _ hyz hxy hzx
    | exact hP _ _ hxy hzx hyz
    | contradiction

def Compatible {V : Type*} {t : ℕ} (I : Finset V) (J : Finset (Fin t))
    (P : V → Prop) : Prop :=
  ∀ x ∈ I, ∀ j ∈ J, ¬ P x

def Avoids {V : Type*} (I : Finset V) (P : V → Prop) : Prop :=
  ∀ x ∈ I, ¬ P x

/-- Exact rank-cap equivalence for a nonempty twin completion. The new
part has no edges, so every subset of it is available. -/
theorem completion_cap_iff {V : Type*} (t s : ℕ) (ht : 0 < t)
    (P : V → Prop) (oldInd : Finset V → Prop) :
    (∀ (I : Finset V) (J : Finset (Fin t)), oldInd I →
      Compatible I J P → I.card + J.card ≤ s+t) ↔
    (∀ I, oldInd I → I.card ≤ s+t) ∧
    (∀ I, oldInd I → Avoids I P → I.card ≤ s) := by
  constructor
  · intro h
    constructor
    · intro I hi
      have hI := h I ∅ hi (by simp [Compatible])
      simpa using hI
    · intro I hi ha
      have hI := h I Finset.univ hi (by
        intro x hx j hj
        exact ha x hx)
      simp at hI
      omega
  · rintro ⟨hp, hs⟩ I J hi hc
    by_cases hJ : J.Nonempty
    · obtain ⟨j,hj⟩ := hJ
      have ha : Avoids I P := by
        intro x hx
        exact hc x hx j hj
      have hI := hs I hi ha
      have hJ' := Finset.card_le_card (Finset.subset_univ J)
      simp at hJ'
      omega
    · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      simpa [he] using hp I hi

/-- Exact arithmetic consequence of fitting the completed graph in the
rank-p Ramsey order bound. -/
theorem completion_order (n p s M : ℕ) (hs : s ≤ p)
    (h : n + (p-s) ≤ M) : n ≤ M - (p-s) := by omega

/-- Removing a nonempty twin class and deleting its common neighborhood
gives the required private-rank bound, by the full twin witness. -/
theorem private_rank_of_completion {V : Type*} (t p : ℕ) (ht : t ≤ p)
    (P : V → Prop) (oldInd : Finset V → Prop)
    (h : ∀ (I : Finset V) (J : Finset (Fin t)), oldInd I →
      Compatible I J P → I.card + J.card ≤ p) :
    ∀ I, oldInd I → Avoids I P → I.card ≤ p-t := by
  intro I hi ha
  have hh := h I Finset.univ hi (by
    intro x hx j hj
    exact ha x hx)
  simp at hh
  omega

end Erdos165.TwinCompletion

#print axioms Erdos165.TwinCompletion.completion_triangleFree
#print axioms Erdos165.TwinCompletion.completion_cap_iff
#print axioms Erdos165.TwinCompletion.completion_order
#print axioms Erdos165.TwinCompletion.private_rank_of_completion
