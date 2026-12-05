import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Residual

namespace Erdos165.Residual

variable {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

/-- On extending S by one vertex, its old residual is partitioned into the
chosen vertex, its residual neighbors, and the new residual. -/
theorem extension_partition (loopless : ∀ x, ¬ E x x) (vertices S : Finset V) {x : V}
    (hx : x ∈ outside E vertices S) :
    (outside E vertices (insert x S)).card + 1 +
      (neighbors E (outside E vertices S) x).card = (outside E vertices S).card := by
  let R := outside E vertices S
  let A := outside E vertices (insert x S)
  let N := neighbors E R x
  have eq : insert x A ∪ N = R := by
    ext y
    have iy : y ∈ A ↔ y ∈ R ∧ y ≠ x ∧ ¬ E x y := by
      simp only [A, R, outside, Finset.mem_filter, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hy, ⟨ne, my⟩, clear⟩
        exact ⟨⟨hy, my, fun z hz => clear z (Or.inr hz)⟩, ne, clear x (Or.inl rfl)⟩
      · rintro ⟨⟨hy, my, clear⟩, ne, noadj⟩
        refine ⟨hy, ⟨ne, my⟩, ?_⟩
        intro z hz
        rcases hz with rfl | hz
        · exact noadj
        · exact clear z hz
    constructor
    · intro h
      rcases Finset.mem_union.mp h with ha | hn
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hx
        · exact (iy.mp ha).1
      · exact (Finset.mem_filter.mp hn).1
    · intro h
      by_cases yx : y = x
      · subst y
        exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      by_cases adj : E x y
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,adj⟩)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (iy.mpr ⟨h,yx,adj⟩))
  have xa : x ∉ A := by
    intro ha
    exact (Finset.mem_filter.mp ha).2.1 (Finset.mem_insert_self _ _)
  have dis : Disjoint (insert x A) N := by
    apply Finset.disjoint_left.mpr
    intro y hy hn
    have adj := (Finset.mem_filter.mp hn).2
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact loopless y adj
    · exact (Finset.mem_filter.mp hy).2.2 x (Finset.mem_insert_self _ _) adj
  change A.card + 1 + N.card = R.card
  rw [← eq, Finset.card_union_of_disjoint dis, Finset.card_insert_of_notMem xa]

/-- The ordered number of edges of the residual accounts for every neighbor
deleted across the possible first extensions. -/
theorem total_extension_budget (loopless : ∀ x, ¬ E x x) (vertices S : Finset V) :
    let R := outside E vertices S
    (∑ x ∈ R, (outside E vertices (insert x S)).card) + R.card +
      (∑ x ∈ R, (neighbors E R x).card) = R.card * R.card := by
  dsimp only
  let R := outside E vertices S
  have point := Finset.sum_congr (s₁ := R) rfl
    (fun x hx => extension_partition E loopless vertices S hx)
  simpa [Finset.sum_add_distrib, R] using point

end Erdos165.Residual

#print axioms Erdos165.Residual.extension_partition
#print axioms Erdos165.Residual.total_extension_budget
