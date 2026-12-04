module

public import MaximumBasis

@[expose] public section
namespace JSP801
open Finset

/-- The parity of the sum of an odd-valued finite set equals its cardinality parity. -/
theorem emod_sum_odd (S : Finset ℤ) (h : ∀ a ∈ S, a % 2 = 1) :
    S.sum id % 2 = (S.card : ℤ) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h' : ∀ b ∈ S, b % 2 = 1 := fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    have ha' := h a (Finset.mem_insert_self a S)
    have hi := ih h'
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    change (a + S.sum id) % 2 = ((S.card : ℤ) + 1) % 2
    rw [Int.add_emod a,ha',hi,Int.add_comm 1,Int.emod_add_emod]

/-- Every ternary representation of an exterior odd value on a positive odd
five-basis uses either three or five coordinates. -/
theorem support_three_or_five {A D P Q : Finset ℤ} {x : ℤ}
    (subD : D ⊆ A) (hxA : x ∈ A) (hxD : x ∉ D) (cardD : D.card = 5)
    (positive : ∀ a ∈ A, 0 < a) (odd : ∀ a ∈ A, a % 2 = 1)
    (hP : P ⊆ D) (hQ : Q ⊆ D) (hPQ : Disjoint P Q) (e : x = P.sum id - Q.sum id) :
    P.card + Q.card = 3 ∨ P.card + Q.card = 5 := by
  classical
  have bound := Finset.card_le_card (Finset.union_subset hP hQ)
  rw [Finset.card_union_of_disjoint hPQ,cardD] at bound
  have px := positive x hxA
  have ox := odd x hxA
  have p := emod_sum_odd P fun a ha ↦ odd a (subD (hP ha))
  have q := emod_sum_odd Q fun a ha ↦ odd a (subD (hQ ha))
  by_cases one : P.card + Q.card = 1
  · by_cases pe : P.card = 0
    · have qe : Q.card = 1 := by omega
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp qe
      have pos := positive a (subD (hQ (Finset.mem_singleton_self a)))
      rw [Finset.card_eq_zero.mp pe] at e
      simp only [Finset.sum_empty,Finset.sum_singleton,id_eq,zero_sub] at e
      omega
    · have qe : Q.card = 0 := by omega
      have p1 : P.card = 1 := by omega
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp p1
      rw [Finset.card_eq_zero.mp qe] at e
      simp only [Finset.sum_singleton,Finset.sum_empty,id_eq,sub_zero] at e
      exact False.elim (hxD (e ▸ hP (Finset.mem_singleton_self a)))
  · omega

/-- All exterior points have a signed triple or full-support representation. -/
theorem MaximumSumBasis.represents_three_or_five {A D : Finset ℤ}
    (basis : MaximumSumBasis A D) (cardD : D.card = 5)
    (positive : ∀ a ∈ A, 0 < a) (odd : ∀ a ∈ A, a % 2 = 1)
    {x : ℤ} (hxA : x ∈ A) (hxD : x ∉ D) :
    ∃ P Q : Finset ℤ, P ⊆ D ∧ Q ⊆ D ∧ Disjoint P Q ∧ x = P.sum id - Q.sum id ∧
      (P.card + Q.card = 3 ∨ P.card + Q.card = 5) := by
  obtain ⟨P,Q,hP,hQ,hd,e⟩ := basis.represents hxA hxD
  exact ⟨P,Q,hP,hQ,hd,e,support_three_or_five basis.subset hxA hxD cardD positive odd hP hQ hd e⟩

#print axioms support_three_or_five
#print axioms MaximumSumBasis.represents_three_or_five
end JSP801
