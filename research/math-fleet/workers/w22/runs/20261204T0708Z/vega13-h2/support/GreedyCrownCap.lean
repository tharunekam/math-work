import GreedyCrown

/-!
# Actual cost certificates for arbitrary bipartite support patterns

For the exact H2 hypotheses, the core together with either independent crown
class has mass strictly less than two fifths. Hence the first color can always
be retained in full. The remaining cost certificate is a homogeneous quadratic
after total mass is restored in place of the normalized constant one half.
-/

namespace W22Vega13

open scoped BigOperators

theorem greedy_crown_sparse_half_of_cost_cap
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : 25 * (2 * min (∑ x ∈ A, w x) (1 / 2 - ∑ x ∈ I, w x) *
      (1 / 2 - (∑ x ∈ I, w x) - min (∑ x ∈ A, w x) (1 / 2 - ∑ x ∈ I, w x))) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsum, hquad⟩ :=
    greedy_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsum, ?_⟩
  linarith

/-- An arbitrary isolated-core/bipartite-crown pattern closes an admissible H2
input as soon as its capacity and actual quadratic cost are certified. -/
theorem sparse_half_of_bipartite_pattern
    (w : Vertex → ℝ) (hw : Admissible w)
    (I A B : Finset Vertex)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ Adj x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ Adj x y)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : 25 * (2 * (∑ x ∈ A, w x) *
      (1 / 2 - (∑ x ∈ I, w x) - (∑ x ∈ A, w x))) ≤ 1) : SparseHalf w := by
  have hI_A : ∀ x ∈ I ∪ A, ∀ y ∈ I ∪ A, ¬ Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxi | hxa
    · exact hI x hxi y (Finset.mem_union_left B hy) hxy
    · rcases Finset.mem_union.mp hy with hyi | hya
      · exact hI y hyi x (Finset.mem_union_left B (Finset.mem_union_right I hxa))
          ((adj_symm x y).mp hxy)
      · exact hA x hxa y hya hxy
  have hmass := hw.independent (I ∪ A) hI_A
  rw [Finset.sum_union hIA] at hmass
  have ha0 : 0 ≤ ∑ x ∈ A, w x := Finset.sum_nonneg fun x _ => hw.nonneg x
  have hcore : (∑ x ∈ I, w x) ≤ 1 / 2 := by linarith
  have hfit : (∑ x ∈ A, w x) ≤ 1 / 2 - (∑ x ∈ I, w x) := by linarith
  apply greedy_crown_sparse_half_of_cost_cap Adj adj_symm w hw.nonneg I A B
    hIA hIB hAB hI hA hB hcore hcover
  rw [min_eq_left hfit]
  exact hcost

#print axioms greedy_crown_sparse_half_of_cost_cap
#print axioms sparse_half_of_bipartite_pattern

end W22Vega13
