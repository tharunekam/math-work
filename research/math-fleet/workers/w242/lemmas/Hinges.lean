import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Star

namespace DurerFleet

/-- Two affine placements agreeing at the endpoints agree everywhere on their hinge line. -/
theorem agree_on_hinge_line {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f g : E →ᵃ[ℝ] F) (a b : E)
    (ha : f a = g a) (hb : f b = g b) :
    Set.EqOn f g (affineSpan ℝ ({a, b} : Set E)) := by
  apply AffineMap.eqOn_affineSpan
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- In particular the two facet placements stay glued along the full uncut edge. -/
theorem agree_on_hinge {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f g : E →ᵃ[ℝ] F) (a b : E)
    (ha : f a = g a) (hb : f b = g b) :
    Set.EqOn f g (convexHull ℝ ({a, b} : Set E)) :=
  (agree_on_hinge_line f g a b ha hb).mono (convexHull_subset_affineSpan _)

/-- The dual graph retaining exactly the three hinges along a tetrahedron's base is a tree. -/
theorem dual_star_isTree :
    (SimpleGraph.fromRel fun i j : Fin 4 => i ≠ j ∧ (i = 3 ∨ j = 3)).IsTree := by
  have heq : (SimpleGraph.fromRel fun i j : Fin 4 =>
      i ≠ j ∧ (i = 3 ∨ j = 3)) = SimpleGraph.starGraph 3 := by
    ext i j
    rw [SimpleGraph.fromRel_adj, SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨hn, h | h⟩
      · exact ⟨hn, h.2⟩
      · exact ⟨hn, h.2.symm⟩
    · intro h
      exact ⟨h.1, Or.inl h⟩
  rw [heq]
  exact SimpleGraph.isTree_starGraph 3

/-- The same tree result on the original facet subtype once its incidence has been identified. -/
theorem isTree_of_base_facet {V : Type*} (G : SimpleGraph V) (index : V ≃ Fin 4)
    (h : ∀ i j, G.Adj i j ↔ i ≠ j ∧ (index i = 3 ∨ index j = 3)) : G.IsTree := by
  let base := index.symm 3
  have hbase (i : V) : index i = 3 ↔ i = base := by
    constructor
    · intro hi
      apply index.injective
      simpa only [base, Equiv.apply_symm_apply] using hi
    · rintro rfl
      exact index.apply_symm_apply 3
  have heq : G = SimpleGraph.starGraph base := by
    ext i j
    rw [h, SimpleGraph.starGraph_adj, hbase, hbase]
  rw [heq]
  exact SimpleGraph.isTree_starGraph base

end DurerFleet
