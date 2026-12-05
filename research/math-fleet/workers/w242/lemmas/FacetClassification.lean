import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace DurerFleet

open Set

/-- A supporting plane selects exactly the face spanned by the vertices that it contains. -/
theorem exposed_eq_hull_vertices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) (F : Set E) (hF : IsExposed ℝ (convexHull ℝ (S : Set E)) F) :
    F = convexHull ℝ ((S : Set E) ∩ F) := by
  have hcomp := hF.isCompact (S.finite_toSet.isCompact_convexHull ℝ)
  have hconv := hF.convex (convex_convexHull ℝ (S : Set E))
  have hext : F.extremePoints ℝ ⊆ (S : Set E) ∩ F := by
    intro x hx
    exact ⟨extremePoints_convexHull_subset (hF.isExtreme.extremePoints_subset_extremePoints hx),
      extremePoints_subset hx⟩
  apply Set.Subset.antisymm _ (convexHull_min inter_subset_right hconv)
  exact (closure_convexHull_extremePoints hcomp hconv).symm.subset.trans <|
    closure_minimal (convexHull_mono hext)
      ((S.finite_toSet.subset inter_subset_left).isClosed_convexHull ℝ)

end DurerFleet
