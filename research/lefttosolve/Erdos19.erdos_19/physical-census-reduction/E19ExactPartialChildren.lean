import E19PartialChild

namespace E19ExactPartialChildren
open scoped BigOperators

def H1 : Prop := ∀ (P : Finset (Finset (Fin 13))) (S : Finset (Fin 13)),
  (∀ A ∈ P, 2 ≤ A.card) →
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ A ∈ P, A.card ≤ 5) → S.card ≤ 12 →
  (∀ A ∈ P.filter (fun A => 3 ≤ A.card), A ⊆ S) →
  (∑ A ∈ P.filter (fun A => 3 ≤ A.card), (A.card.choose 2 - 1)) ≤ 23 →
  (P.filter fun A => 3 ≤ A.card).card = 6 →
  ∃ c : P → Fin 12, ∀ A B : P, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (P : Finset (Finset (Fin 13))) (S : Finset (Fin 13)),
  (∀ A ∈ P, 2 ≤ A.card) →
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ A ∈ P, A.card ≤ 5) → S.card ≤ 12 →
  (∀ A ∈ P.filter (fun A => 3 ≤ A.card), A ⊆ S) →
  (∑ A ∈ P.filter (fun A => 3 ≤ A.card), (A.card.choose 2 - 1)) ≤ 23 →
  (P.filter fun A => 3 ≤ A.card).card = 9 →
  ∃ c : P → Fin 12, ∀ A B : P, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem six (complete : E19PartialChild.RankComplete 6) : H1 := by
  intro P S minimum linear upper sites inside paid rank
  exact E19PartialChild.solve_partial complete P S minimum linear upper sites inside paid rank

theorem nine (complete : E19PartialChild.RankComplete 9) : H2 := by
  intro P S minimum linear upper sites inside paid rank
  exact E19PartialChild.solve_partial complete P S minimum linear upper sites inside paid rank

end E19ExactPartialChildren
#print axioms E19ExactPartialChildren.six
#print axioms E19ExactPartialChildren.nine
