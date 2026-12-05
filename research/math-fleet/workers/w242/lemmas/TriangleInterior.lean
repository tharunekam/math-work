import PlanarSectors
import RelativeInterior

namespace DurerFleet

open Set

/-- First coordinate in the ordered basis of two independent planar edge directions. -/
private noncomputable def edgeCoord (u v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun w := det w v / det u v
  map_add' x y := by
    change ((x 0 + y 0) * v 1 - (x 1 + y 1) * v 0) / det u v = _
    unfold det
    ring
  map_smul' c x := by
    change ((c * x 0) * v 1 - (c * x 1) * v 0) / det u v = c * (det x v / det u v)
    unfold det
    ring

private lemma det_swap (u v : Plane) : det v u = -det u v := by unfold det; ring

private lemma edgeCoord_parts (u v : Plane) (h : det u v ≠ 0) :
    edgeCoord u v 0 = 0 ∧ edgeCoord u v u = 1 ∧ edgeCoord u v v = 0 := by
  refine ⟨map_zero _, div_self h, ?_⟩
  change det v v / det u v = 0
  have hv : det v v = 0 := by unfold det; ring
  simp [hv]

private lemma edgeCoord_expansion (u v w : Plane) (huv : det u v ≠ 0) :
    w = edgeCoord u v w • u + edgeCoord v u w • v := by
  have hvu : det v u ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr huv
  ext i
  change w i = det w v / det u v * u i + det w u / det v u * v i
  field_simp [huv, hvu]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;> unfold det <;> ring

/-- In any affine planar realization of a facet with noncollinear images, the
relative interior lies strictly between its two hinge rays at each vertex. -/
theorem facet_interior_mem_openCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →ᵃ[ℝ] Plane) (a b c x : V) (h : det (f b - f a) (f c - f a) ≠ 0)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ ({a,b,c} : Set V))) :
    f x - f a ∈ OpenCone (f b - f a) (f c - f a) := by
  let u := f b - f a
  let v := f c - f a
  have huv : det u v ≠ 0 := h
  have hvu : det v u ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr huv
  let shift := f - AffineMap.const ℝ V (f a)
  have hs (z : V) : shift z = f z - f a := rfl
  have ha : shift a = 0 := by rw [hs, sub_self]
  let g := (edgeCoord u v).toAffineMap.comp shift
  let g' := (edgeCoord v u).toAffineMap.comp shift
  obtain ⟨hu0, huu, huv0⟩ := edgeCoord_parts u v huv
  obtain ⟨hv0, hvv, hvu0⟩ := edgeCoord_parts v u hvu
  have hga : g a = 0 := by change edgeCoord u v (shift a) = 0; rw [ha, hu0]
  have hgb : g b = 1 := huu
  have hgc : g c = 0 := huv0
  have hga' : g' a = 0 := by change edgeCoord v u (shift a) = 0; rw [ha, hv0]
  have hgb' : g' b = 0 := hvu0
  have hgc' : g' c = 1 := hvv
  have h₁ : 0 < g x := pos_in_triangle g (by rw [hga]) (by rw [hgb]; norm_num)
    (by rw [hgc]) (show b ∈ ({a,b,c} : Set V) by simp) (by rw [hgb]; norm_num) hx
  have h₂ : 0 < g' x := pos_in_triangle g' (by rw [hga']) (by rw [hgb'])
    (by rw [hgc']; norm_num) (show c ∈ ({a,b,c} : Set V) by simp) (by rw [hgc']; norm_num) hx
  exact ⟨g x, g' x, h₁, h₂, edgeCoord_expansion u v (f x - f a) huv⟩

end DurerFleet
