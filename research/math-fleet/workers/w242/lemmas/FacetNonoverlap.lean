import TriangleInterior

namespace DurerFleet

open Set InnerProductGeometry

private lemma det_of_mem_openCone {u v x : Plane} (hx : x ∈ OpenCone u v) :
    ∃ t : ℝ, 0 < t ∧ det u x = t * det u v := by
  obtain ⟨s, t, _, ht, rfl⟩ := hx
  exact ⟨t, ht, by rw [det_right_mix, det_self, mul_zero, zero_add]⟩

/-- Facets lying on opposite sides of a common planar hinge have disjoint open images. -/
theorem hinged_facet_interiors_disjoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V →ᵃ[ℝ] Plane) (a b c d : V) (ha : g a = f a) (hb : g b = f b)
    (hop : det (f b - f a) (f c - f a) * det (f b - f a) (g d - f a) < 0) :
    Disjoint (f '' intrinsicInterior ℝ (convexHull ℝ ({a,b,c} : Set V)))
      (g '' intrinsicInterior ℝ (convexHull ℝ ({a,b,d} : Set V))) := by
  have hl : det (f b - f a) (f c - f a) ≠ 0 := by intro h; simp [h] at hop
  have hr : det (g b - g a) (g d - g a) ≠ 0 := by
    rw [hb, ha]
    intro h
    simp [h] at hop
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨s, hs, h₁⟩ := det_of_mem_openCone (facet_interior_mem_openCone f a b c x hl hx)
  obtain ⟨t, ht, h₂⟩ := det_of_mem_openCone (facet_interior_mem_openCone g a b d y hr hy)
  rw [hb, ha, hxy] at h₂
  have hneg := mul_neg_of_pos_of_neg (mul_pos hs ht) hop
  have hid :
      (s * t) * (det (f b - f a) (f c - f a) * det (f b - f a) (g d - f a)) =
      (det (f b - f a) (f x - f a)) ^ 2 := by
    calc
      _ = (s * det (f b - f a) (f c - f a)) *
          (t * det (f b - f a) (g d - f a)) := by ring
      _ = _ := by rw [← h₁, ← h₂, sq]
  rw [hid] at hneg
  exact (not_lt_of_ge (sq_nonneg _)) hneg

/-- Side facets of a planar tetrahedral net share a base vertex.  Disjoint
sectors at that vertex imply disjoint images of their relative interiors. -/
theorem side_facet_interiors_disjoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V →ᵃ[ℝ] Plane) (o p q s t : V) (ho : g o = f o)
    (h₁ : 0 < det (f p - f o) (f q - f o))
    (h₂ : 0 < det (f q - f o) (g s - g o))
    (h₃ : 0 < det (g s - g o) (g t - g o))
    (hsum : angle (f p - f o) (f q - f o) + angle (f q - f o) (g s - g o) +
      angle (g s - g o) (g t - g o) ≤ 2 * Real.pi) :
    Disjoint (f '' intrinsicInterior ℝ (convexHull ℝ ({o,p,q} : Set V)))
      (g '' intrinsicInterior ℝ (convexHull ℝ ({o,s,t} : Set V))) := by
  have hsec := openCone_disjoint_of_angle_sum _ _ _ _ h₁ h₂ h₃ hsum
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  apply Set.disjoint_left.mp hsec (facet_interior_mem_openCone f o p q x h₁.ne' hx)
  convert facet_interior_mem_openCone g o s t y h₃.ne' hy using 1 <;> rw [hxy, ho]

end DurerFleet
