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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spanning family of n+1 points in dimension n is an affine basis. -/
noncomputable def basisOfHullInterior [FiniteDimensional ℝ E] {n : ℕ}
    (p : Fin (n + 1) → E) (hdim : Module.finrank ℝ E = n)
    (h : (interior (convexHull ℝ (range p))).Nonempty) : AffineBasis (Fin (n + 1)) ℝ E := by
  have hs : affineSpan ℝ (range p) = ⊤ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp h
  have hv : vectorSpan ℝ (range p) = ⊤ := by
    rw [← direction_affineSpan, hs, AffineSubspace.direction_top]
  refine ⟨p, (affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin _)).2 ?_, hs⟩
  simpa [hv] using hdim

/-- The hull of an indexed set of vertices. -/
def vertexHull {ι : Type*} (p : ι → E) (t : Finset ι) : Set E :=
  convexHull ℝ (p '' (t : Set ι))

/-- Every exposed face is indexed by exactly the original vertices that lie on it. -/
theorem exposed_eq_vertexHull {ι : Type*} [Fintype ι] (p : ι → E)
    (F : Set E) (hF : IsExposed ℝ (convexHull ℝ (range p)) F) :
    ∃ t : Finset ι, F = vertexHull p t ∧ ∀ i, i ∈ t ↔ p i ∈ F := by
  classical
  let S := Finset.univ.image p
  let t := Finset.univ.filter (fun i => p i ∈ F)
  have hS : (S : Set E) = range p := by simp [S]
  have heq : ((S : Set E) ∩ F) = p '' (t : Set ι) := by
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      rw [hS] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, by simpa [t] using hxF, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by rw [hS]; exact ⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  refine ⟨t, ?_, fun i => by simp [t]⟩
  calc F = convexHull ℝ ((S : Set E) ∩ F) :=
          exposed_eq_hull_vertices S F (by rwa [hS])
       _ = vertexHull p t := by rw [heq]; rfl

/-- In a simplex the dimension of a nonempty indexed hull counts its vertices minus one. -/
theorem finrank_vertexHull {ι : Type*} {p : ι → E} (hp : AffineIndependent ℝ p)
    {t : Finset ι} {k : ℕ} (hc : t.card = k + 1) :
    Module.finrank ℝ (vectorSpan ℝ (vertexHull p t)) = k := by
  classical
  unfold vertexHull
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  simpa only [Finset.coe_image] using hp.finrank_vectorSpan_image_finset hc

end DurerFleet
