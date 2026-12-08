import RamseyHollowRank
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Erdos77DiagonalExtension

variable {F V S : Type*} [Field F] [Fintype V] [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- Restricting to a principal block of full rank leaves a spanning
family of columns, even when the chosen index map is not injective. -/
theorem columns_span_of_principal_rank (M : Matrix V V F) (e : S → V)
    (full : M.rank ≤ (M.submatrix e e).rank) (v : V) :
    ∃ x : S → F, ∀ u, M u v = ∑ i, M u (e i) * x i := by
  classical
  let B := M.submatrix id e
  have incl : LinearMap.range B.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro w ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  have getRank := B.rank_submatrix_le e id
  have rankge : M.rank ≤ B.rank := full.trans (show (M.submatrix e e).rank ≤ B.rank from getRank)
  have same := Submodule.eq_of_le_of_finrank_le incl rankge
  have member : M.col v ∈ LinearMap.range B.mulVecLin := by
    rw [same,Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨v,rfl⟩
  obtain ⟨x, hx⟩ := member
  exact ⟨x, fun u => (congrFun hx u).symm⟩

/-- A rank-saturating hollow clique determines the entire matrix from its
incidences with the clique. -/
theorem saturated_trace (M : Matrix V V F) (e : S → V)
    (sym : ∀ v w, M v w = M w v)
    (block : M.submatrix e e = (hollow : Matrix S S F))
    (full : M.rank ≤ (M.submatrix e e).rank)
    (badChar : (Fintype.card S : F) = 1) :
    (∀ v, (∑ i, M (e i) v) = 0) ∧
      (∀ u v, M u v = -(∑ i, M (e i) u * M (e i) v)) := by
  classical
  have coords {v : V} {x : S → F} (rep : ∀ u, M u v = ∑ i, M u (e i) * x i)
      (i : S) : M (e i) v = (∑ j, x j) - x i := calc
    M (e i) v = ∑ j, M (e i) (e j) * x j := rep (e i)
    _ = ((M.submatrix e e).mulVecLin x) i := rfl
    _ = (∑ j, x j) - x i := by rw [block, hollow_act]
  have sumzero (v : V) : (∑ i,M (e i) v) = 0 := by
    obtain ⟨x,rep⟩ := columns_span_of_principal_rank M e full v
    simp_rw [coords rep]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, badChar,
      one_mul, sub_self]
  refine ⟨sumzero,?_⟩
  intro u v
  obtain ⟨x,rep⟩ := columns_span_of_principal_rank M e full v
  have along : ∑ i, M (e i) u * M (e i) v =
      (∑ i,M (e i) u)*(∑ j,x j) - M u v := calc
    _ = ∑ i, M (e i) u * ((∑ j,x j)-x i) :=
      Finset.sum_congr rfl fun i _ => by rw [coords rep i]
    _ = (∑ i,M (e i) u)*(∑ j,x j) - (∑ i,M (e i) u*x i) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
    _ = _ := by
      have same : (∑ i,M (e i) u*x i) = M u v := by
        rw [rep u]
        exact Finset.sum_congr rfl (fun i _ => by rw [sym (e i) u])
      rw [same]
  rw [along, sumzero, zero_mul, zero_sub, neg_neg]

/-- Boolean entries in every spanning-clique trace force all diagonal
entries to vanish over *any* field of the exceptional characteristic. -/
theorem saturated_diagonal_zero (M : Matrix V V F) (e : S → V)
    (sym : ∀ v w, M v w = M w v)
    (block : M.submatrix e e = (hollow : Matrix S S F))
    (full : M.rank ≤ (M.submatrix e e).rank)
    (badChar : (Fintype.card S : F) = 1)
    (binary : ∀ i v, M (e i) v = 0 ∨ M (e i) v = 1) (v : V) : M v v = 0 := by
  obtain ⟨vanish,recall⟩ := saturated_trace M e sym block full badChar
  have squares : ∑ i,M (e i) v * M (e i) v = ∑ i,M (e i) v := by
    apply Finset.sum_congr rfl
    intro i _
    rcases binary i v with h | h <;> simp [h]
  rw [recall v v,squares,vanish,neg_zero]

end Erdos77DiagonalExtension

#print axioms Erdos77DiagonalExtension.columns_span_of_principal_rank
#print axioms Erdos77DiagonalExtension.saturated_trace
#print axioms Erdos77DiagonalExtension.saturated_diagonal_zero
