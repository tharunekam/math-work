import CollinearPopular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace Erdos132.CollinearPopular
open Finset
open scoped BigOperators

/-- From a fixed line site, earlier sites give distinct positive gaps. -/
theorem earlier_bound (x : Nat → ℝ) (ordered : StrictMono x) (D : Finset ℝ) (j : Nat) :
    ((range j).filter (fun i => x j-x i∈D)).card≤min j D.card := by
  classical
  apply le_min
  · exact (card_le_card (filter_subset _ _)).trans (by simp)
  · apply card_le_card_of_injOn (fun i => x j-x i)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i _ k _ eq
      exact ordered.injective (by linarith)

private theorem initial_sum (f : Nat) : 2*(∑ i∈range f, i)+f=f*f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [sum_range_succ]
    nlinarith

theorem clipped_sum (f t : Nat) :
    2*(∑ j∈range (f+t), min j f)+f*(f+1)=2*(f+t)*f := by
  rw [sum_range_add]
  have left : (∑ i∈range f, min i f) = ∑ i∈range f, i := by
    apply sum_congr rfl
    intro i hi
    exact min_eq_left (Nat.le_of_lt (mem_range.mp hi))
  have right : (∑ i∈range t, min (f+i) f)=t*f := by
    simp [min_eq_right (Nat.le_add_right _ _)]
  rw [left,right]
  nlinarith [initial_sum f]

/-- The bound applies simultaneously to every finite palette of realized line gaps. -/
theorem line_contribution (x : Nat → ℝ) (ordered : StrictMono x) (D : Finset ℝ)
    (m : Nat) (enough : D.card≤m) :
    2*(∑ j∈range m, ((range j).filter (fun i => x j-x i∈D)).card)+D.card*(D.card+1)
      ≤2*m*D.card := by
  classical
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le enough
  have row := sum_le_sum (s:=range (D.card+t)) (fun j _ => earlier_bound x ordered D j)
  calc
    _ ≤ 2*(∑ j∈range (D.card+t), min j D.card)+D.card*(D.card+1) := by omega
    _ = _ := clipped_sum D.card t

end Erdos132.CollinearPopular

#print axioms Erdos132.CollinearPopular.earlier_bound
#print axioms Erdos132.CollinearPopular.clipped_sum
#print axioms Erdos132.CollinearPopular.line_contribution
