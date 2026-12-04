import Core
import Mathlib.LinearAlgebra.Matrix.Rank

namespace W01MO364725.PairPrime.HalfRank
open Submodule Module
open scoped Classical

/-- The genuine oriented tetrahedron-to-triangle matrix restricted to the chosen
rows and columns, with the canonical integer coefficient mapped into the field. -/
def boundaryMatrix {m : ℕ} (K : Type*) [Field K] (R S : Finset (Face m)) :
    Matrix (↥R) (↥S) K := fun r t => col K R t.val r

theorem matrix_rank_eq_colRank {m : ℕ} (K : Type*) [Field K] (R S : Finset (Face m)) :
    (boundaryMatrix K R S).rank = colRank K R S := by
  rw [Matrix.rank_eq_finrank_span_cols, colRank, Set.image_eq_range]
  rfl

/-- Independent rational columns attaining the entire restricted rational rank. -/
theorem choose_columns {m : ℕ} (R S : Finset (Face m)) :
    ∃ U ⊆ S, LinearIndepOn ℚ (col ℚ R) (U : Set (Face m)) ∧ colRank ℚ R S = U.card := by
  classical
  obtain ⟨b, hb, _, hsp, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (R := ℚ) (v := col ℚ R)) (Set.empty_subset (S : Set (Face m)))
  let U := b.toFinset
  have eqb : (U : Set (Face m)) = b := Set.coe_toFinset _
  have sub : U ⊆ S := fun a ha => hb (eqb ▸ ha)
  have ind : LinearIndepOn ℚ (col ℚ R) (U : Set (Face m)) := eqb ▸ hi
  refine ⟨U,sub,ind,?_⟩
  have eqsp : span ℚ (col ℚ R '' (S : Set (Face m))) =
      span ℚ (col ℚ R '' (U : Set (Face m))) := by
    rw [eqb]
    exact le_antisymm (span_le.mpr hsp) (span_mono (Set.image_mono hb))
  change finrank ℚ (span ℚ (col ℚ R '' (S : Set (Face m)))) = U.card
  rw [eqsp,Set.image_eq_range,finrank_span_eq_card ind]
  exact Fintype.card_coe U

/-- For any row set of genuine triangles and any column set, the rational rank
of the restricted original boundary matrix is at most twice its rank over any field.
Columns of sizes other than four vanish on all the selected rows. -/
theorem tetrahedron_boundary_half_rank {m : ℕ} (K : Type*) [Field K]
    (R S : Finset (Face m)) (tri : ∀ r ∈ R, r.card = 3) :
    (boundaryMatrix ℚ R S).rank ≤ 2 * (boundaryMatrix K R S).rank := by
  rw [matrix_rank_eq_colRank,matrix_rank_eq_colRank]
  obtain ⟨U,hU,ind,eqr⟩ := choose_columns R S
  rw [eqr]
  exact (independent_half_rank K R tri U ind).trans (Nat.mul_le_mul_left _ (colRank_mono K R hU))

#print axioms boundaryMatrix
#print axioms matrix_rank_eq_colRank
#print axioms choose_columns
#print axioms tetrahedron_boundary_half_rank
end W01MO364725.PairPrime.HalfRank
