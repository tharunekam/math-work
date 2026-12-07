import Mathlib

namespace Erdos132.RareForeignEdges

open scoped BigOperators

/-- An ambient edge contributes to at most one of the selected length fibers. -/
theorem fiber_mass {α β : Type*} [DecidableEq β] (E : Finset α) (S : Finset β) (lab : α → β) :
    (∑ d ∈ S, (E.filter fun e => lab e = d).card) ≤ E.card := by
  classical
  let V := E.filter fun e => lab e ∈ S
  have maps : Set.MapsTo lab (V : Set α) (S : Set β) :=
    fun e he => (Finset.mem_filter.mp he).2
  have partition := Finset.card_eq_sum_card_fiberwise maps
  have keep (d : β) (hd : d ∈ S) :
      (V.filter fun e => lab e = d) = E.filter fun e => lab e = d := by
    ext e
    simp only [V,Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,by simpa only [h.2] using hd⟩,h.2⟩
  calc
    _ = ∑ d ∈ S, (V.filter fun e => lab e = d).card := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [keep d hd]
    _ = V.card := partition.symm
    _ ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)

/-- The true foreign support pays once per owned label, even when many foreign
charts realize it. The predicate may also mark all edges touching an outsider. -/
theorem assigned_budget {α β : Type*} [DecidableEq β] (E : Finset α) (S : Finset β)
    (lab : α → β) (foreign : α → Prop) [DecidablePred foreign] (extra : β → ℕ)
    (need : ∀ d ∈ S, extra d ≤ ((E.filter foreign).filter fun e => lab e = d).card) :
    (∑ d ∈ S, extra d) ≤ (E.filter foreign).card :=
  (Finset.sum_le_sum need).trans (fiber_mass (E.filter foreign) S lab)

theorem equal_charge {α β : Type*} [DecidableEq β] (E : Finset α) (S : Finset β)
    (lab : α → β) (foreign : α → Prop) [DecidablePred foreign] (k : ℕ)
    (need : ∀ d ∈ S, k ≤ ((E.filter foreign).filter fun e => lab e = d).card) :
    S.card*k ≤ (E.filter foreign).card := by
  simpa using assigned_budget E S lab foreign (fun _ => k) need

/-- Localizing the equal-spoke energy to observers on sparsely occupied
absolute-height levels gives either a linear population bound or a quadratic
bound from the unequal-height incidences. -/
theorem thin_alternative (h N t Q d : ℕ)
    (energy : (h*N)^2 ≤ d*(2*h*t*N+Q)) :
    h*N ≤ 4*d*t ∨ (h*N)^2 ≤ 2*d*Q := by
  by_cases small : h*N ≤ 4*d*t
  · exact Or.inl small
  · right
    have order : 4*d*t < h*N := Nat.lt_of_not_ge small
    have hpos : 0 < h*N := lt_of_le_of_lt (Nat.zero_le _) order
    have gap := Nat.mul_lt_mul_of_pos_right order hpos
    nlinarith only [energy,gap]

#print axioms fiber_mass
#print axioms assigned_budget
#print axioms equal_charge
#print axioms thin_alternative

end Erdos132.RareForeignEdges
