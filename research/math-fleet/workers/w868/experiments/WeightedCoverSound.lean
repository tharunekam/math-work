import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.BigOperators

namespace W868.CoverSearch

open scoped BigOperators

/-- A family of candidate colours, indexed with possible repetition, escapes
whenever its total nonnegative weight exceeds the sum of the tolls paid by
the attachments. Each toll may depend on the actual attachment's size. -/
theorem weighted_escape {C A : Type*} {k m : Nat}
    (palette : Fin k → C) (attachments : Fin m → A) (blocks : A → C → Prop)
    [(a : A) → (c : C) → Decidable (blocks a c)] (weight : Fin k → Int) (nonnegative : ∀ i, 0 ≤ weight i)
    (toll : Fin m → Int)
    (charge : ∀ j, (∑ i : Fin k, if blocks (attachments j) (palette i) then weight i else 0) ≤ toll j)
    (surplus : (∑ j, toll j) < ∑ i, weight i) :
    ∃ i, ∀ j, ¬ blocks (attachments j) (palette i) := by
  classical
  by_contra miss
  have touched (i : Fin k) : ∃ j, blocks (attachments j) (palette i) := by
    by_contra untouched
    exact miss ⟨i,fun j h => untouched ⟨j,h⟩⟩
  let effect (j : Fin m) (i : Fin k) : Int :=
    if blocks (attachments j) (palette i) then weight i else 0
  have fresh (j : Fin m) (i : Fin k) : 0 ≤ effect j i := by
    unfold effect
    split
    · exact nonnegative i
    · exact le_rfl
  have needed (i : Fin k) : weight i ≤ ∑ j, effect j i := by
    obtain ⟨j,blocked⟩ := touched i
    calc
      weight i = effect j i := by simp [effect,blocked]
      _ ≤ ∑ j, effect j i := Finset.single_le_sum (fun z _ => fresh z i) (Finset.mem_univ j)
  have total : (∑ i, weight i) ≤ ∑ j, toll j := calc
    _ ≤ ∑ i, ∑ j, effect j i := Finset.sum_le_sum (fun i _ => needed i)
    _ = ∑ j, ∑ i, effect j i := Finset.sum_comm
    _ ≤ ∑ j, toll j := Finset.sum_le_sum (fun j _ => charge j)
  exact (not_lt_of_ge total) surplus

end W868.CoverSearch

#print axioms W868.CoverSearch.weighted_escape
