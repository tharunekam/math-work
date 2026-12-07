import W868Draft.CountedCoverSearch
import W868Draft.WeightedCoverSound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace W868.CoverSearch

open scoped BigOperators

private theorem four_times {A : Type*} {cost : A → Nat} (xs : List A)
    (floor : ∀ s ∈ xs, 4 ≤ cost s) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem affordable_at {A : Type*} {cost : A → Nat} {m budget : Nat}
    (xs : List A) (size : xs.length = m) (floor : ∀ a ∈ xs, 4 ≤ cost a)
    (fits : (xs.map cost).sum ≤ budget) {s : A} (inside : s ∈ xs) :
    cost s + 4*(m-1) ≤ budget := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
  have rest := four_times (cost:=cost) (pre++post) (by
    intro a h
    rcases List.mem_append.mp h with earlier | later
    · exact floor _ (List.mem_append_left _ earlier)
    · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
  simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons] at rest size fits
  omega

private theorem sum_cost {A : Type*} (cost : A → Nat) (xs : List A) :
    (∑ j : Fin xs.length, (cost (xs.get j) : Int)) = ((xs.map cost).sum : Int) := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    change (∑ j : Fin (xs.length+1), (cost ((s::xs).get j) : Int)) = _
    rw [Fin.sum_univ_succ]
    simpa using congrArg (fun y : Int => (cost s : Int) + y) ih

/-- Certificate leaf for a fixed count of attachments. The offset is signed
because the number of charges is exact. -/
theorem counted_weights {A C : Type*} {k m budget : Nat}
    {cost : A → Nat} {blocks : A → C → Prop} [d : (a : A) → (c : C) → Decidable (blocks a c)]
    {pool : C → Prop} (palette : Fin k → C) (valid : ∀ i, pool (palette i))
    (w : Fin k → Int) (nonneg : ∀ i, 0 ≤ w i)
    (scale offset : Int) (scaleNonneg : 0 ≤ scale)
    (price : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget →
      (∑ i : Fin k, if blocks s (palette i) then w i else 0) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < ∑ i, w i) :
    CountSafe cost blocks pool budget m := by
  intro xs size floor fits
  subst m
  let toll (j : Fin xs.length) := scale * (cost (xs.get j) : Int) + offset
  have budgetInt : ((xs.map cost).sum : Int) ≤ (budget : Int) := by exact_mod_cast fits
  have tollCap : (∑ j, toll j) ≤ scale * (budget : Int) + offset * (xs.length : Int) := by
    calc
      _ = scale * ((xs.map cost).sum : Int) + (xs.length : Int) * offset := by
        simp only [toll]
        rw [Finset.sum_add_distrib,←Finset.mul_sum,sum_cost]
        congr 1
        simp
      _ ≤ scale * (budget : Int) + (xs.length : Int)*offset :=
        add_le_add (mul_le_mul_of_nonneg_left budgetInt scaleNonneg) le_rfl
      _ = _ := by ring
  obtain ⟨i,safe⟩ := weighted_escape palette xs.get blocks w nonneg toll
    (fun j => price _ (floor _ (List.get_mem _ _)) (affordable_at xs rfl floor fits (List.get_mem _ _)))
    (lt_of_le_of_lt tollCap excess)
  refine ⟨palette i,valid i,?_⟩
  intro s hs
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs
  exact safe j

end W868.CoverSearch

#print axioms W868.CoverSearch.affordable_at
#print axioms W868.CoverSearch.counted_weights
