import OMAReductions.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1
import Mathlib

/-!
An edge unfolding of an arbitrary tetrahedron. Keep the three edges of one base facet as
hinges and unfold the remaining facets onto the exterior sides of those edges. At each
base vertex the three spatial rays have total pairwise angle at most a full turn, so the
two open side sectors cannot meet. The original statement is credited to @Dugongue.
-/

namespace DurerFleet

open InnerProductGeometry

/-- The three face angles meeting at a tetrahedral vertex have total at most
a full turn. The inequality also holds for degenerate triples of rays. -/
theorem three_ray_perimeter {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y z : V) : angle x y + angle y z + angle z x ≤ 2 * Real.pi := by
  have h := angle_le_angle_add_angle x (-z) y
  rw [angle_neg_right, angle_neg_left, angle_comm x z, angle_comm z y] at h
  linarith

end DurerFleet

namespace DurerFleet

open InnerProductGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def det (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

def OpenCone (u v : Plane) : Set Plane :=
  {x | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • u + t • v}

private lemma det_left_mix (s t : ℝ) (u v w : Plane) :
    det (s • u + t • v) w = s * det u w + t * det v w := by
  change (s * u 0 + t * v 0) * w 1 - (s * u 1 + t * v 1) * w 0 = _
  unfold det
  ring

lemma det_right_mix (s t : ℝ) (u v w : Plane) :
    det u (s • v + t • w) = s * det u v + t * det u w := by
  change u 0 * (s * v 1 + t * w 1) - u 1 * (s * v 0 + t * w 0) = _
  unfold det
  ring

lemma det_self (u : Plane) : det u u = 0 := by unfold det; ring

private lemma angle_split {u x v : Plane} (hx : x ≠ 0) (h : x ∈ OpenCone u v) :
    angle u v = angle u x + angle x v := by
  obtain ⟨s, t, hs, ht, h⟩ := h
  apply angle_eq_angle_add_add_angle_add_of_mem_span hx
  rw [Submodule.mem_span_pair]
  exact ⟨⟨s, hs.le⟩, ⟨t, ht.le⟩, by change s • u + t • v = x; exact h.symm⟩

private lemma opposite_mem {x a b : Plane} (hab : 0 < det a b)
    (hbx : 0 < det b x) (hxa : 0 < det x a) : -x ∈ OpenCone a b := by
  refine ⟨det b x / det a b, det x a / det a b, div_pos hbx hab, div_pos hxa hab, ?_⟩
  ext i
  change -x i = det b x / det a b * a i + det x a / det a b * b i
  field_simp [ne_of_gt hab]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;> unfold det <;> ring

private lemma angle_pos_of_det_pos {u v : Plane} (h : 0 < det u v) : 0 < angle u v := by
  apply lt_of_le_of_ne (angle_nonneg u v)
  intro heq
  obtain ⟨_, s, _, rfl⟩ := angle_eq_zero_iff.mp heq.symm
  change 0 < u 0 * (s * u 1) - u 1 * (s * u 0) at h
  linarith only [show u 0 * (s * u 1) - u 1 * (s * u 0) = 0 by ring, h]

/-- Two leaves on adjacent sides of the base face have disjoint open sectors
at their common vertex whenever the three consecutive angles use at most a full turn. -/
theorem openCone_disjoint_of_angle_sum (l a b r : Plane)
    (hla : 0 < det l a) (hab : 0 < det a b) (hbr : 0 < det b r)
    (hsum : angle l a + angle a b + angle b r ≤ 2 * Real.pi) :
    Disjoint (OpenCone l a) (OpenCone b r) := by
  apply Set.disjoint_left.mpr
  intro x hleft hright
  obtain ⟨s, t, hs, ht, heq⟩ := hleft
  obtain ⟨p, q, hp, hq, hfr⟩ := hright
  have hxa : 0 < det x a := by
    rw [heq, det_left_mix, det_self, mul_zero, add_zero]
    exact mul_pos hs hla
  have hlx : 0 < det l x := by
    rw [heq, det_right_mix, det_self, mul_zero, zero_add]
    exact mul_pos ht hla
  have hbx : 0 < det b x := by
    rw [hfr, det_right_mix, det_self, mul_zero, zero_add]
    exact mul_pos hq hbr
  have hx : x ≠ 0 := by
    intro h
    rw [h] at hlx
    simp [det] at hlx
  have h₁ := angle_split hx (show x ∈ OpenCone l a from ⟨s, t, hs, ht, heq⟩)
  have h₂ := angle_split (neg_ne_zero.mpr hx) (opposite_mem hab hbx hxa)
  have h₃ := angle_split hx (show x ∈ OpenCone b r from ⟨p, q, hp, hq, hfr⟩)
  rw [angle_neg_right, angle_neg_left, angle_comm a x, angle_comm x b] at h₂
  linarith [angle_pos_of_det_pos hlx, angle_nonneg x r]

end DurerFleet

namespace DurerFleet

open Set
open scoped Topology

/-- A nonconstant supporting affine functional is strictly positive in the relative
interior if it is nonnegative on the set and positive somewhere on that set. -/
theorem pos_on_intrinsicInterior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V →ᵃ[ℝ] ℝ) {F : Set V} (hF : ∀ z ∈ F, 0 ≤ g z)
    {p x : V} (hp : p ∈ F) (hpos : 0 < g p) (hx : x ∈ intrinsicInterior ℝ F) :
    0 < g x := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
  have hxy : y ∈ (Subtype.val ⁻¹' F : Set (affineSpan ℝ F)) := interior_subset hy
  by_contra! h
  have hz := le_antisymm h (hF y hxy)
  let ray (t : ℝ) : affineSpan ℝ F :=
    ⟨AffineMap.lineMap (y : V) p t,
      AffineMap.lineMap_mem t y.property (subset_affineSpan ℝ _ hp)⟩
  have hcont : Continuous ray := by
    apply Continuous.subtype_mk
    change Continuous (fun t : ℝ => t • (p - (y : V)) + (y : V))
    fun_prop
  have hzray : ray 0 = y := Subtype.ext (by simp [ray])
  have hn : ray ⁻¹' ((↑) ⁻¹' F : Set (affineSpan ℝ F)) ∈ 𝓝 (0 : ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    rw [hzray]
    exact mem_interior_iff_mem_nhds.mp hy
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  have ht : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hm : AffineMap.lineMap (y : V) p (-(r / 2)) ∈ F := hb ht
  have hbad := hF _ hm
  rw [g.apply_lineMap, AffineMap.lineMap_apply_ring', hz, sub_zero, add_zero] at hbad
  exact (not_lt_of_ge hbad) (mul_neg_of_neg_of_pos (by linarith) hpos)

/-- On a triangular facet it suffices to check nonnegativity at the three vertices. -/
theorem pos_in_triangle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V →ᵃ[ℝ] ℝ) {a b c p x : V} (ha : 0 ≤ g a) (hb : 0 ≤ g b) (hc : 0 ≤ g c)
    (hp : p ∈ ({a,b,c} : Set V)) (hpos : 0 < g p)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ ({a,b,c} : Set V))) : 0 < g x := by
  apply pos_on_intrinsicInterior g _ (subset_convexHull ℝ _ hp) hpos hx
  change convexHull ℝ ({a,b,c} : Set V) ⊆ g ⁻¹' Ici 0
  apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage g)
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

end DurerFleet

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
  convert facet_interior_mem_openCone g o s t y h₃.ne' hy using 1
  rw [hxy, ho]

end DurerFleet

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
  refine Set.Subset.antisymm ?_ (convexHull_min inter_subset_right hconv)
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
  rw [hv, finrank_top]
  exact hdim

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
  rw [← Finset.coe_image]
  exact hp.finrank_vectorSpan_image_finset hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of the barycentric coordinates indexed by t is maximized exactly on their face. -/
theorem exposed_vertexHull [FiniteDimensional ℝ E] (b : AffineBasis ι ℝ E)
    (t : Finset ι) (ht : t.Nonempty) :
    IsExposed ℝ (convexHull ℝ (range b)) (vertexHull b t) ∧
      ∀ j, b j ∈ vertexHull b t ↔ j ∈ t := by
  classical
  let P := convexHull ℝ (range b)
  let L : StrongDual ℝ E := ∑ i ∈ t, (b.coord i).linear.toContinuousLinearMap
  let F := L.toExposed P
  have hL (x : E) : L x = (∑ i ∈ t, b.coord i x) - ∑ i ∈ t, b.coord i 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [L, _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [LinearMap.coe_toContinuousLinearMap']
    simpa only [vsub_eq_sub, sub_zero] using (b.coord i).linearMap_vsub x (0 : E)
  have hv (j : ι) : (∑ i ∈ t, b.coord i (b j)) = if j ∈ t then 1 else 0 := by
    simp [AffineBasis.coord_apply]
  have hmemP (j : ι) : b j ∈ P := subset_convexHull ℝ _ ⟨j, rfl⟩
  have hbound {x : E} (hx : x ∈ P) : (∑ i ∈ t, b.coord i x) ≤ 1 := by
    have hx' : ∀ i, 0 ≤ b.coord i x := by
      change x ∈ convexHull ℝ (range b) at hx
      rw [b.convexHull_eq_nonneg_coord] at hx
      exact hx
    calc
      _ ≤ ∑ i, b.coord i x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
        (fun i _ _ => hx' i)
      _ = 1 := b.sum_coord_apply_eq_one x
  have agrees (j : ι) : b j ∈ F ↔ j ∈ t := by
    change (b j ∈ P ∧ ∀ y ∈ P, L y ≤ L (b j)) ↔ j ∈ t
    constructor
    · intro hj
      by_contra hj'
      obtain ⟨k, hk⟩ := ht
      have h := hj.2 (b k) (hmemP k)
      rw [hL, hL, hv, hv, if_pos hk, if_neg hj'] at h
      linarith
    · intro hj
      refine ⟨hmemP j, fun y hy => ?_⟩
      rw [hL, hL, hv, if_pos hj]
      exact sub_le_sub_right (hbound hy) _
  have hF : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨u, hFu, hu⟩ := exposed_eq_vertexHull b F hF
  have hut : u = t := Finset.ext (fun i => (hu i).trans (agrees i))
  subst u
  rw [← hFu]
  exact ⟨hF, agrees⟩

/-- Intersecting two simplex faces retains their common vertices. -/
theorem inter_vertexHull (b : AffineBasis ι ℝ E) (s t : Finset ι) :
    vertexHull b s ∩ vertexHull b t = vertexHull b (s ∩ t) := by
  classical
  let S := Finset.univ.image b
  have hS : (S : Set E) = range b := by simp [S]
  have hi : AffineIndependent ℝ (fun x : (S : Set E) => x.val) := by
    rw [hS]
    exact b.ind.range
  have hs : s.image b ⊆ S := Finset.image_subset_image (Finset.subset_univ s)
  have ht : t.image b ⊆ S := Finset.image_subset_image (Finset.subset_univ t)
  simpa only [vertexHull, Finset.coe_inter, Finset.coe_image, Set.image_inter b.ind.injective]
    using (hi.convexHull_inter hs ht).symm

omit [DecidableEq ι] in
/-- Nonempty exposed faces of dimension k are spanned by exactly k+1 basis vertices. -/
theorem face_vertices_card (b : AffineBasis ι ℝ E) (F : Set E) {k : ℕ}
    (hF : IsExposed ℝ (convexHull ℝ (range b)) F) (hne : F.Nonempty)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) = k) :
    ∃ t : Finset ι, t.card = k + 1 ∧ F = vertexHull b t := by
  obtain ⟨t, hFt, _⟩ := exposed_eq_vertexHull b F hF
  have ht : t.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hFt, he] at hne
    simp [vertexHull] at hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr ht))
  have hdim := finrank_vertexHull b.ind (show t.card = m + 1 from hm)
  rw [← hFt, hd] at hdim
  exact ⟨t, hdim.symm ▸ hm, hFt⟩

/-- The facet opposite a given vertex. -/
def tetraFacet (b : AffineBasis (Fin 4) ℝ E) (i : Fin 4) : Set E :=
  vertexHull b (Finset.univ.erase i)

private lemma three_vertices (i : Fin 4) : (Finset.univ.erase i).card = 3 := by
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem mem_tetraFacet_vertex [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    (i j : Fin 4) : b j ∈ tetraFacet b i ↔ j ≠ i := by
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by rw [three_vertices]; decide)
  simpa [tetraFacet] using (exposed_vertexHull b (Finset.univ.erase i) hne).2 j

theorem tetraFacet_injective [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    Function.Injective (tetraFacet b) := by
  intro i j hij
  by_contra h
  have hm := (mem_tetraFacet_vertex b j i).2 h
  rw [← hij] at hm
  exact (mem_tetraFacet_vertex b i i).1 hm rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma indexed_hull_nonempty (p : ι → E) {t : Finset ι} (ht : t.Nonempty) :
    (vertexHull p t).Nonempty := by
  obtain ⟨i, hi⟩ := ht
  exact ⟨p i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩

/-- These predicates are definitionally the face conditions in the registered problem. -/
def faceFamily (P : Set E) (k : ℕ) : Set (Set E) :=
  {F | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = k}

theorem tetraFacet_mem [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) (i : Fin 4) :
    tetraFacet b i ∈ faceFamily (convexHull ℝ (range b)) 2 := by
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by rw [three_vertices]; decide)
  exact ⟨(exposed_vertexHull b _ hne).1, indexed_hull_nonempty b hne,
    finrank_vertexHull b.ind (three_vertices i)⟩

theorem eq_tetraFacet_of_mem (b : AffineBasis (Fin 4) ℝ E) {F : Set E}
    (hF : F ∈ faceFamily (convexHull ℝ (range b)) 2) : ∃ i, tetraFacet b i = F := by
  obtain ⟨t, ht, hFt⟩ := face_vertices_card b F hF.1 hF.2.1 hF.2.2
  have hco : tᶜ.card = 1 := by rw [Finset.card_compl, ht]; decide
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hco
  have ht' : t = Finset.univ.erase i := by
    calc
      t = tᶜᶜ := (compl_compl t).symm
      _ = ({i} : Finset (Fin 4))ᶜ := by rw [hi]
      _ = Finset.univ.erase i := by ext j; simp
  exact ⟨i, by simpa [tetraFacet, ht'] using hFt.symm⟩

/-- Enumerate all exposed facets by the omitted vertex. -/
noncomputable def tetraFacetEquiv [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    Fin 4 ≃ faceFamily (convexHull ℝ (range b)) 2 :=
  Equiv.ofBijective (fun i => ⟨tetraFacet b i, tetraFacet_mem b i⟩)
    ⟨fun _ _ h => tetraFacet_injective b (congrArg Subtype.val h), fun F => by
      obtain ⟨i, hi⟩ := eq_tetraFacet_of_mem b F.property
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The base facet is opposite vertex 3. Each other facet is hinged to it. -/
def baseHinges (b : AffineBasis (Fin 4) ℝ E) : Set (Set E) :=
  {e | ∃ i : Fin 4, i ≠ 3 ∧ e = tetraFacet b i ∩ tetraFacet b 3}

theorem tetraFacet_inter_is_edge [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    {i j : Fin 4} (hij : i ≠ j) :
    tetraFacet b i ∩ tetraFacet b j ∈ faceFamily (convexHull ℝ (range b)) 1 := by
  let t := Finset.univ.erase i ∩ Finset.univ.erase j
  have heq : t = (Finset.univ.erase i).erase j := by
    ext k
    simp [t, and_comm]
  have hcard : t.card = 2 := by
    have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
    rw [heq, Finset.card_erase_of_mem hj, three_vertices]
  have ht : t.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  have hface : tetraFacet b i ∩ tetraFacet b j = vertexHull b t :=
    inter_vertexHull b _ _
  rw [hface]
  exact ⟨(exposed_vertexHull b t ht).1, indexed_hull_nonempty b ht,
    finrank_vertexHull b.ind hcard⟩

theorem baseHinges_subset_edges [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    baseHinges b ⊆ faceFamily (convexHull ℝ (range b)) 1 := by
  rintro e ⟨i, hi, rfl⟩
  exact tetraFacet_inter_is_edge b hi

theorem facet_inter_mem_baseHinges_iff [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    {i j : Fin 4} (hij : i ≠ j) :
    (tetraFacet b i ∩ tetraFacet b j) ∈ baseHinges b ↔ i = 3 ∨ j = 3 := by
  constructor
  · rintro ⟨k, _, heq⟩
    by_cases hi : i = 3
    · exact Or.inl hi
    right
    by_contra hj
    have hm : b 3 ∈ tetraFacet b i ∩ tetraFacet b j :=
      ⟨(mem_tetraFacet_vertex b i 3).2 (Ne.symm hi),
       (mem_tetraFacet_vertex b j 3).2 (Ne.symm hj)⟩
    rw [heq] at hm
    exact (mem_tetraFacet_vertex b 3 3).1 hm.2 rfl
  · rintro (rfl | rfl)
    · exact ⟨j, Ne.symm hij, Set.inter_comm _ _⟩
    · exact ⟨i, hij, rfl⟩

theorem facet_index_val [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    (F : faceFamily (convexHull ℝ (range b)) 2) :
    tetraFacet b ((tetraFacetEquiv b).symm F) = F.val :=
  congrArg Subtype.val ((tetraFacetEquiv b).apply_symm_apply F)

end DurerFleet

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

namespace DurerFleet

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture
open scoped RealInnerProductSpace

private theorem parallel_of_det_zero {u v : E2} (hu : u ≠ 0) (h : det u v = 0) :
    ∃ r : ℝ, v = r • u := by
  unfold det at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext i
      fin_cases i <;> assumption
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i
    · change v 0 = v 1 / u 1 * u 0
      rw [h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h1
    · change v 1 = v 1 / u 1 * u 1
      field_simp
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · change v 0 = v 0 / u 0 * u 0
      field_simp
    · change v 1 = v 0 / u 0 * u 1
      field_simp
      nlinarith

private theorem det_reflect_edge (u v : E2) :
    det u ((ℝ ∙ u).reflection v) = -det u v := by
  rw [Submodule.reflection_singleton_apply]
  simp only [det, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, two_smul, PiLp.add_apply]
  ring

/-- Choose the orientation of a planar isometry to send the third point to the desired side. -/
private theorem orient_edge_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : W ≃ₗᵢ[ℝ] E2) (u v : W) (u' z : E2) (hu : ‖u‖ = ‖u'‖)
    (hn : ¬ ∃ r : ℝ, v = r • u) (hz : det u' z ≠ 0) :
    ∃ g : W ≃ₗᵢ[ℝ] E2, g u = u' ∧ det u' (g v) * det u' z < 0 := by
  let g := e.trans (((ℝ ∙ (e u - u'))ᗮ).reflection)
  have hgu : g u = u' := Submodule.reflection_sub ((e.norm_map u).trans hu)
  have hu0 : u' ≠ 0 := by
    intro h
    simp [h, det] at hz
  have hn0 : det u' (g v) ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := parallel_of_det_zero hu0 h
    apply hn
    exact ⟨r, g.injective (by rw [map_smul, hgu, hr])⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hn0 hz) with h | h
  · exact ⟨g, hgu, h⟩
  · refine ⟨g.trans ((ℝ ∙ u').reflection), ?_, ?_⟩
    · change (ℝ ∙ u').reflection (g u) = u'
      rw [hgu]
      exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u')
    · change det u' ((ℝ ∙ u').reflection (g v)) * det u' z < 0
      rw [det_reflect_edge, neg_mul]
      exact neg_lt_zero.mpr h

/-- Place a triangular facet isometrically across its prescribed planar hinge. -/
theorem exists_facet_placement (a b c : E3) (a' b' z : E2)
    (hn : ¬ Collinear ℝ ({a,b,c} : Set E3))
    (hd : dist a' b' = dist a b) (hz : det (b' - a') (z - a') ≠ 0) :
    ∃ f : E3 →ᵃ[ℝ] E2, f a = a' ∧ f b = b' ∧
      (∀ x ∈ affineSpan ℝ ({a,b,c} : Set E3), ∀ y ∈ affineSpan ℝ ({a,b,c} : Set E3),
        dist (f x) (f y) = dist x y) ∧
      det (b' - a') (f c - a') * det (b' - a') (z - a') < 0 := by
  classical
  let S : AffineSubspace ℝ E3 := affineSpan ℝ ({a,b,c} : Set E3)
  let W := S.direction
  have ha : a ∈ S := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ S := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ S := subset_affineSpan ℝ _ (by simp)
  let u : W := ⟨b - a, AffineSubspace.vsub_mem_direction (s := S) hb ha⟩
  let v : W := ⟨c - a, AffineSubspace.vsub_mem_direction (s := S) hc ha⟩
  have hdim : Module.finrank ℝ W = 2 := by
    have h := (affineIndependent_iff_not_collinear_set.mpr hn).finrank_vectorSpan
      (n := 2) (by decide)
    change Module.finrank ℝ (affineSpan ℝ ({a,b,c} : Set E3)).direction = 2
    rw [direction_affineSpan]
    have hrange : Set.range ![a,b,c] = ({a,b,c} : Set E3) := by
      simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    rw [← hrange]
    exact h
  let e : W ≃ₗᵢ[ℝ] E2 := ((stdOrthonormalBasis ℝ W).reindex (finCongr hdim)).repr
  have hn' : ¬ ∃ r : ℝ, v = r • u := by
    rintro ⟨r, h⟩
    have h' : c - a = r • (b - a) := congrArg Subtype.val h
    apply hn
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxa | hxb | hxc
    · exact ⟨0, by simp [hxa]⟩
    · exact ⟨1, by simp [hxb]⟩
    · refine ⟨r, ?_⟩
      rw [hxc]
      change c = r • (b - a) + a
      rw [← h']
      abel
  have hnorm : ‖u‖ = ‖b' - a'‖ := by
    change ‖b - a‖ = ‖b' - a'‖
    simpa only [← dist_eq_norm, dist_comm b a, dist_comm b' a'] using hd.symm
  obtain ⟨g, hgu, hgv⟩ := orient_edge_map e u v (b' - a') (z - a') hnorm hn' hz
  let L : E3 →ₗ[ℝ] E2 := g.toLinearEquiv.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  have hL (w : W) : L w = g w := by
    change g (W.orthogonalProjectionOnto w) = g w
    simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  let f : E3 →ᵃ[ℝ] E2 := AffineMap.mk' (fun x => L (x - a) + a') L a (by
    intro x
    simp)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change L (a - a) + a' = a'
    simp
  · change L (u : E3) + a' = b'
    rw [hL, hgu, sub_add_cancel]
  · intro x hx y hy
    let w : W := ⟨x - y, AffineSubspace.vsub_mem_direction (s := S) hx hy⟩
    change dist (L (x - a) + a') (L (y - a) + a') = dist x y
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : L (x - a) + a' - (L (y - a) + a') = L (x - y) := by
      rw [map_sub, map_sub, map_sub]
      abel
    rw [hsub]
    change ‖L (w : E3)‖ = ‖w‖
    rw [hL, g.norm_map]
  · change det (b' - a') (L (v : E3) + a' - a') * det (b' - a') (z - a') < 0
    simpa only [add_sub_cancel_right, hL] using hgv

end DurerFleet

namespace DurerFleet

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- A map isometric on a facet preserves the three-point angles of that facet. -/
theorem facet_angle_eq {S : Set E3} (f : E3 → E2)
    (hf : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = dist x y)
    {a b c : E3} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    EuclideanGeometry.angle (f a) (f b) (f c) = EuclideanGeometry.angle a b c := by
  have h := EuclideanGeometry.side_side_side (hf a ha b hb) (hf b hb c hc) (hf c hc a ha)
  exact EuclideanGeometry.angle_eq_of_congruent h 0 1 2

/-- Place the base triangle with its first edge on the positive horizontal axis and its
third vertex strictly to the left of this oriented edge. -/
theorem exists_base_placement (a b c : E3) (hn : ¬ Collinear ℝ ({a,b,c} : Set E3)) :
    ∃ f : E3 →ᵃ[ℝ] E2, f a = 0 ∧ f b = PiLp.single 2 (0 : Fin 2) (dist a b) ∧
      (∀ x ∈ affineSpan ℝ ({a,b,c} : Set E3), ∀ y ∈ affineSpan ℝ ({a,b,c} : Set E3),
        dist (f x) (f y) = dist x y) ∧
      0 < det (f b - f a) (f c - f a) := by
  let edge : E2 := PiLp.single 2 (0 : Fin 2) (dist a b)
  let below : E2 := PiLp.single 2 (1 : Fin 2) (-1 : ℝ)
  have hd : 0 < dist a b := dist_pos.mpr (ne₁₂_of_not_collinear hn)
  have he : dist (0 : E2) edge = dist a b := by
    simp [edge, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  have hdet : det (edge - 0) (below - 0) = -dist a b := by
    simp [edge, below, det]
  have hz : det (edge - 0) (below - 0) ≠ 0 := by rw [hdet]; linarith
  obtain ⟨f, ha, hb, hf, horient⟩ :=
    exists_facet_placement a b c 0 edge below hn he hz
  refine ⟨f, ha, hb, hf, ?_⟩
  rw [hb, ha]
  rw [hdet] at horient
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr hd.le))) horient

end DurerFleet

namespace DurerFleet

open Set InnerProductGeometry
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- Oriented twice-area around the first point. -/
def area (a b c : E2) : ℝ := det (b - a) (c - a)

lemma area_rotate (a b c : E2) : area b c a = area a b c := by
  simp only [area, det, PiLp.sub_apply]
  ring

private lemma area_swap_first (a b c : E2) : area b a c = -area a b c := by
  simp only [area, det, PiLp.sub_apply]
  ring

private lemma area_swap_last (a b c : E2) : area a c b = -area a b c := by
  simp only [area, det, PiLp.sub_apply]
  ring

def FacetIsometry (f : E3 →ᵃ[ℝ] E2) (a b c : E3) : Prop :=
  ∀ x ∈ affineSpan ℝ ({a,b,c} : Set E3), ∀ y ∈ affineSpan ℝ ({a,b,c} : Set E3),
    dist (f x) (f y) = dist x y

/-- The leaf hinged along the directed edge from a to b, with tetrahedral apex d. -/
structure SidePlacement (base : E3 →ᵃ[ℝ] E2) (a b d : E3) where
  map : E3 →ᵃ[ℝ] E2
  first : map a = base a
  second : map b = base b
  isometric : FacetIsometry map a b d
  outward : area (base a) (base b) (map d) < 0

noncomputable def makeSidePlacement (base : E3 →ᵃ[ℝ] E2) (a b c d : E3)
    (hn : ¬ Collinear ℝ ({a,b,d} : Set E3))
    (hd : dist (base a) (base b) = dist a b) (harea : 0 < area (base a) (base b) (base c)) :
    SidePlacement base a b d := by
  classical
  have h := exists_facet_placement a b d (base a) (base b) (base c) hn hd harea.ne'
  let f := Classical.choose h
  obtain ⟨ha, hb, hiso, hsign⟩ := Classical.choose_spec h
  refine ⟨f, ha, hb, hiso, ?_⟩
  by_contra! hnonneg
  exact (not_lt_of_ge (mul_nonneg hnonneg harea.le)) hsign

theorem SidePlacement.disjoint_base {base : E3 →ᵃ[ℝ] E2} {a b c d : E3}
    (s : SidePlacement base a b d) (harea : 0 < area (base a) (base b) (base c)) :
    Disjoint (base '' intrinsicInterior ℝ (convexHull ℝ ({a,b,c} : Set E3)))
      (s.map '' intrinsicInterior ℝ (convexHull ℝ ({a,b,d} : Set E3))) :=
  hinged_facet_interiors_disjoint base s.map a b c d s.first s.second
    (mul_neg_of_pos_of_neg harea s.outward)

private theorem angle_on_face (f : E3 →ᵃ[ℝ] E2) {a b c u v w : E3}
    (h : FacetIsometry f a b c)
    (hu : u ∈ ({a,b,c} : Set E3)) (hv : v ∈ ({a,b,c} : Set E3)) (hw : w ∈ ({a,b,c} : Set E3)) :
    angle (f u - f v) (f w - f v) = angle (u - v) (w - v) :=
  facet_angle_eq f h (subset_affineSpan ℝ _ hu) (subset_affineSpan ℝ _ hv)
    (subset_affineSpan ℝ _ hw)

/-- The two side leaves at a base vertex have disjoint open images. Their angle
bound is exactly the perimeter inequality for the three spatial edge rays. -/
theorem SidePlacement.disjoint_at_vertex {base : E3 →ᵃ[ℝ] E2} {a b c d : E3}
    (next : SidePlacement base a b d) (prev : SidePlacement base c a d)
    (hbase : FacetIsometry base a b c) (harea : 0 < area (base a) (base b) (base c)) :
    Disjoint (next.map '' intrinsicInterior ℝ (convexHull ℝ ({a,d,b} : Set E3)))
      (prev.map '' intrinsicInterior ℝ (convexHull ℝ ({a,c,d} : Set E3))) := by
  apply side_facet_interiors_disjoint next.map prev.map a d b c d
    (prev.second.trans next.first.symm)
  · change 0 < area (next.map a) (next.map d) (next.map b)
    rw [next.first, next.second, area_swap_last]
    exact neg_pos.mpr next.outward
  · rw [next.first, next.second, prev.first, prev.second]
    exact harea
  · change 0 < area (prev.map a) (prev.map c) (prev.map d)
    rw [prev.first, prev.second, area_swap_first]
    exact neg_pos.mpr prev.outward
  · have he₁ : angle (next.map d - next.map a) (next.map b - next.map a) =
        angle (d - a) (b - a) := angle_on_face next.map next.isometric (by simp) (by simp) (by simp)
    have he₂ : angle (base b - base a) (base c - base a) =
        angle (b - a) (c - a) := angle_on_face base hbase (by simp) (by simp) (by simp)
    have he₃ : angle (prev.map c - prev.map a) (prev.map d - prev.map a) =
        angle (c - a) (d - a) := angle_on_face prev.map prev.isometric (by simp) (by simp) (by simp)
    rw [he₁, he₃, next.first, next.second, prev.first, prev.second, he₂]
    exact three_ray_perimeter (d - a) (b - a) (c - a)

end DurerFleet

namespace DurerFleet

open Set
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- The four affine maps, indexed by the omitted tetrahedral vertex. -/
def netMap (bc ca ab base : E3 →ᵃ[ℝ] E2) : Fin 4 → E3 →ᵃ[ℝ] E2 := ![bc, ca, ab, base]

lemma tetraFacet_zero (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 0 = convexHull ℝ ({b 1, b 2, b 3} : Set E3) := by
  have h : (Finset.univ.erase (0 : Fin 4)) = {1,2,3} := by decide
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

lemma tetraFacet_one (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 1 = convexHull ℝ ({b 2, b 0, b 3} : Set E3) := by
  have h : (Finset.univ.erase (1 : Fin 4)) = {2,0,3} := by decide
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

lemma tetraFacet_two (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 2 = convexHull ℝ ({b 0, b 1, b 3} : Set E3) := by
  have h : (Finset.univ.erase (2 : Fin 4)) = {0,1,3} := by decide
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

lemma tetraFacet_three (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 3 = convexHull ℝ ({b 0, b 1, b 2} : Set E3) := by
  have h : (Finset.univ.erase (3 : Fin 4)) = {0,1,2} := by decide
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

private lemma rotate_three_set {α : Type*} (a b c : α) :
    ({b, c, a} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem disjoint_four (I : Fin 4 → Set E2)
    (h₃₀ : Disjoint (I 3) (I 0)) (h₃₁ : Disjoint (I 3) (I 1))
    (h₃₂ : Disjoint (I 3) (I 2)) (h₂₁ : Disjoint (I 2) (I 1))
    (h₀₂ : Disjoint (I 0) (I 2)) (h₁₀ : Disjoint (I 1) (I 0)) :
    ∀ i j, i ≠ j → Disjoint (I i) (I j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | assumption
    | apply Disjoint.symm; assumption

/-- All six unordered pairs of unfolded tetrahedral facets have disjoint relative interiors. -/
theorem netMap_disjoint (b : AffineBasis (Fin 4) ℝ E3) (base : E3 →ᵃ[ℝ] E2)
    (hbase : FacetIsometry base (b 0) (b 1) (b 2))
    (harea : 0 < area (base (b 0)) (base (b 1)) (base (b 2)))
    (ab : SidePlacement base (b 0) (b 1) (b 3))
    (bc : SidePlacement base (b 1) (b 2) (b 3))
    (ca : SidePlacement base (b 2) (b 0) (b 3)) :
    ∀ i j : Fin 4, i ≠ j →
      Disjoint (netMap bc.map ca.map ab.map base i '' intrinsicInterior ℝ (tetraFacet b i))
        (netMap bc.map ca.map ab.map base j '' intrinsicInterior ℝ (tetraFacet b j)) := by
  let I (i : Fin 4) := netMap bc.map ca.map ab.map base i '' intrinsicInterior ℝ (tetraFacet b i)
  have harea' : 0 < area (base (b 1)) (base (b 2)) (base (b 0)) := by
    rw [area_rotate]; exact harea
  have harea'' : 0 < area (base (b 2)) (base (b 0)) (base (b 1)) := by
    rw [area_rotate]; exact harea'
  have h120 : ({b 1,b 2,b 0} : Set E3) = {b 0,b 1,b 2} :=
    rotate_three_set (b 0) (b 1) (b 2)
  have h201 : ({b 2,b 0,b 1} : Set E3) = {b 0,b 1,b 2} :=
    (rotate_three_set (b 2) (b 0) (b 1)).symm
  have h031 : ({b 0,b 3,b 1} : Set E3) = {b 0,b 1,b 3} :=
    congrArg (insert (b 0)) (Set.pair_comm (b 3) (b 1))
  have h023 : ({b 0,b 2,b 3} : Set E3) = {b 2,b 0,b 3} :=
    Set.insert_comm _ _ _
  have h132 : ({b 1,b 3,b 2} : Set E3) = {b 1,b 2,b 3} :=
    congrArg (insert (b 1)) (Set.pair_comm (b 3) (b 2))
  have h103 : ({b 1,b 0,b 3} : Set E3) = {b 0,b 1,b 3} :=
    Set.insert_comm _ _ _
  have h230 : ({b 2,b 3,b 0} : Set E3) = {b 2,b 0,b 3} :=
    congrArg (insert (b 2)) (Set.pair_comm (b 3) (b 0))
  have h213 : ({b 2,b 1,b 3} : Set E3) = {b 1,b 2,b 3} :=
    Set.insert_comm _ _ _
  have hbase' : FacetIsometry base (b 1) (b 2) (b 0) := by
    simpa only [FacetIsometry, h120] using hbase
  have hbase'' : FacetIsometry base (b 2) (b 0) (b 1) := by
    simpa only [FacetIsometry, h201] using hbase
  have image0 : I 0 = bc.map '' intrinsicInterior ℝ (convexHull ℝ ({b 1,b 2,b 3} : Set E3)) := by
    change bc.map '' intrinsicInterior ℝ (tetraFacet b 0) = _
    rw [tetraFacet_zero]
  have image1 : I 1 = ca.map '' intrinsicInterior ℝ (convexHull ℝ ({b 2,b 0,b 3} : Set E3)) := by
    change ca.map '' intrinsicInterior ℝ (tetraFacet b 1) = _
    rw [tetraFacet_one]
  have image2 : I 2 = ab.map '' intrinsicInterior ℝ (convexHull ℝ ({b 0,b 1,b 3} : Set E3)) := by
    change ab.map '' intrinsicInterior ℝ (tetraFacet b 2) = _
    rw [tetraFacet_two]
  have image3 : I 3 = base '' intrinsicInterior ℝ (convexHull ℝ ({b 0,b 1,b 2} : Set E3)) := by
    change base '' intrinsicInterior ℝ (tetraFacet b 3) = _
    rw [tetraFacet_three]
  have h₃₀ : Disjoint (I 3) (I 0) := by
    rw [image3, image0]
    simpa only [h120] using bc.disjoint_base harea'
  have h₃₁ : Disjoint (I 3) (I 1) := by
    rw [image3, image1]
    simpa only [h201] using ca.disjoint_base harea''
  have h₃₂ : Disjoint (I 3) (I 2) := by
    rw [image3, image2]
    exact ab.disjoint_base harea
  have h₂₁ : Disjoint (I 2) (I 1) := by
    rw [image2, image1]
    simpa only [h031, h023] using ab.disjoint_at_vertex ca hbase harea
  have h₀₂ : Disjoint (I 0) (I 2) := by
    rw [image0, image2]
    simpa only [h132, h103] using bc.disjoint_at_vertex ab hbase' harea'
  have h₁₀ : Disjoint (I 1) (I 0) := by
    rw [image1, image0]
    simpa only [h230, h213] using ca.disjoint_at_vertex bc hbase'' harea''
  exact disjoint_four I h₃₀ h₃₁ h₃₂ h₂₁ h₀₂ h₁₀

end DurerFleet

namespace DurerFleet

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- The planar base ABC and the three congruent triangles glued to its cyclic edges. -/
structure OutwardTetrahedron (a b c d : E3) where
  base : E3 →ᵃ[ℝ] E2
  metric : FacetIsometry base a b c
  positiveAB : 0 < area (base a) (base b) (base c)
  positiveBC : 0 < area (base b) (base c) (base a)
  positiveCA : 0 < area (base c) (base a) (base b)
  ab : SidePlacement base a b d
  bc : SidePlacement base b c d
  ca : SidePlacement base c a d

/-- All four facets can be placed simultaneously along the three base hinges. -/
theorem exists_outward_tetrahedron_placements (a b c d : E3)
    (hABC : ¬ Collinear ℝ ({a,b,c} : Set E3))
    (hABD : ¬ Collinear ℝ ({a,b,d} : Set E3))
    (hBCD : ¬ Collinear ℝ ({b,c,d} : Set E3))
    (hCAD : ¬ Collinear ℝ ({c,a,d} : Set E3)) : Nonempty (OutwardTetrahedron a b c d) := by
  obtain ⟨f, _, _, hf, hab⟩ := exists_base_placement a b c hABC
  have hab' : 0 < area (f a) (f b) (f c) := hab
  have hbc : 0 < area (f b) (f c) (f a) := by rwa [area_rotate]
  have hca : 0 < area (f c) (f a) (f b) := by rwa [area_rotate]
  have ha : a ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  exact ⟨{
    base := f
    metric := hf
    positiveAB := hab'
    positiveBC := hbc
    positiveCA := hca
    ab := makeSidePlacement f a b c d hABD (hf a ha b hb) hab'
    bc := makeSidePlacement f b c a d hBCD (hf b hb c hc) hbc
    ca := makeSidePlacement f c a b d hCAD (hf c hc a ha) hca
  }⟩

end DurerFleet

namespace DurerFleet

open Set OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- The actual dual graph on the exposed faces is the three-edge star. -/
theorem dual_hinges_tree (b : AffineBasis (Fin 4) ℝ E3) :
    (SimpleGraph.fromRel (fun F G : faces (convexHull ℝ (range b)) 2 =>
      (F : Set E3) ∩ G ∈ baseHinges b)).IsTree := by
  let e := (tetraFacetEquiv b).symm
  apply isTree_of_base_facet _ e
  intro F G
  change (F ≠ G ∧ ((F : Set E3) ∩ G ∈ baseHinges b ∨ (G : Set E3) ∩ F ∈ baseHinges b)) ↔ _
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, (facet_inter_mem_baseHinges_iff b (e.injective.ne hne)).1 ?_⟩
      simpa only [e, facet_index_val] using h
    · refine ⟨hne, (facet_inter_mem_baseHinges_iff b (e.injective.ne hne)).1 ?_⟩
      simpa only [e, facet_index_val, Set.inter_comm (G : Set E3) (F : Set E3)] using h
  · rintro ⟨hne, h⟩
    refine ⟨hne, Or.inl ?_⟩
    have hh := (facet_inter_mem_baseHinges_iff b (e.injective.ne hne)).2 h
    simpa only [e, facet_index_val] using hh

/-- Agreement at the two common vertices of a side and the base extends to their entire hinge. -/
theorem side_agrees_on_hinge (b : AffineBasis (Fin 4) ℝ E3) (f : Fin 4 → E3 →ᵃ[ℝ] E2)
    (hv : ∀ i : Fin 4, i ≠ 3 → ∀ k : Fin 4, k ≠ i → k ≠ 3 → f i (b k) = f 3 (b k))
    {i : Fin 4} (hi : i ≠ 3) :
    EqOn (f i) (f 3) (tetraFacet b i ∩ tetraFacet b 3) := by
  let t := (Finset.univ.erase i) ∩ (Finset.univ.erase (3 : Fin 4))
  have hface : tetraFacet b i ∩ tetraFacet b 3 = vertexHull b t := inter_vertexHull b _ _
  rw [hface]
  apply Set.EqOn.mono (convexHull_subset_affineSpan _)
  apply AffineMap.eqOn_affineSpan
  rintro x ⟨k, hk, rfl⟩
  have h : k ≠ i ∧ k ≠ 3 := by simpa [t, and_comm] using hk
  exact hv i hi k h.1 h.2

/-- Four compatible indexed placements give the exact edge unfolding in the registered statement. -/
theorem unfolding_of_indexed_placements (b : AffineBasis (Fin 4) ℝ E3)
    (f : Fin 4 → E3 →ᵃ[ℝ] E2)
    (hiso : ∀ i, ∀ x ∈ tetraFacet b i, ∀ y ∈ tetraFacet b i,
      dist (f i x) (f i y) = dist x y)
    (hglue : ∀ i : Fin 4, i ≠ 3 → ∀ k : Fin 4, k ≠ i → k ≠ 3 → f i (b k) = f 3 (b k))
    (hdisj : ∀ i j, i ≠ j → Disjoint
      (f i '' intrinsicInterior ℝ (tetraFacet b i)) (f j '' intrinsicInterior ℝ (tetraFacet b j))) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (range b)) := by
  classical
  let idx (F : Set E3) := if h : F ∈ faces (convexHull ℝ (range b)) 2 then
    (tetraFacetEquiv b).symm ⟨F,h⟩ else 3
  have repr (F : Set E3) (hF : F ∈ faces (convexHull ℝ (range b)) 2) :
      tetraFacet b (idx F) = F := by
    simpa only [idx, dif_pos hF] using facet_index_val b ⟨F,hF⟩
  refine ⟨baseHinges b, fun F => f (idx F), baseHinges_subset_edges b, dual_hinges_tree b, ?_, ?_, ?_⟩
  · intro F hF
    simpa only [repr F hF] using hiso (idx F)
  · intro F hF G hG hFG
    by_cases heq : idx F = idx G
    · intro x _
      change f (idx F) x = f (idx G) x
      rw [heq]
    have hm : tetraFacet b (idx F) ∩ tetraFacet b (idx G) ∈ baseHinges b := by
      simpa only [repr F hF, repr G hG] using hFG
    rcases (facet_inter_mem_baseHinges_iff b heq).1 hm with hf | hg
    · have hn : idx G ≠ 3 := by simpa only [hf] using Ne.symm heq
      have hh := (side_agrees_on_hinge b f hglue hn).symm
      intro x hx
      change f (idx F) x = f (idx G) x
      rw [hf]
      apply hh
      rw [repr G hG, ← hf, repr F hF, Set.inter_comm]
      exact hx
    · have hn : idx F ≠ 3 := by simpa only [hg] using heq
      have hh := side_agrees_on_hinge b f hglue hn
      intro x hx
      change f (idx F) x = f (idx G) x
      rw [hg]
      apply hh
      rw [repr F hF, ← hg, repr G hG]
      exact hx
  · intro F hF G hG hFG
    have hne : idx F ≠ idx G := by
      intro hh
      exact hFG ((repr F hF).symm.trans ((congrArg (tetraFacet b) hh).trans (repr G hG)))
    simpa only [repr F hF, repr G hG] using hdisj (idx F) (idx G) hne

/-- Enumerate the given four generators and obtain the affine basis from ambient interior. -/
theorem unfolding_of_four_vertices
    (solve : ∀ b : AffineBasis (Fin 4) ℝ E3, HasNonOverlappingEdgeUnfolding (convexHull ℝ (range b)))
    (S : Finset E3) (hc : S.card = 4) (h : (interior (convexHull ℝ (S : Set E3))).Nonempty) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
  classical
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let p : Fin 4 → E3 := fun i => (e i).val
  have hp : range p = (S : Set E3) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      refine ⟨e.symm ⟨x,hx⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  let b : AffineBasis (Fin 4) ℝ E3 := basisOfHullInterior (n := 3) p (by simp) (by rwa [hp])
  have hb : (b : Fin 4 → E3) = p := rfl
  simpa only [hb, hp] using solve b

end DurerFleet

namespace DurerFleet

open Set OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- Three differently indexed vertices of an affine basis are noncollinear. -/
theorem basis_triangle_noncollinear (b : AffineBasis (Fin 4) ℝ E3) (v : Fin 3 → Fin 4)
    (hv : Function.Injective v) : ¬ Collinear ℝ ({b (v 0), b (v 1), b (v 2)} : Set E3) := by
  apply affineIndependent_iff_not_collinear_set.mp
  have hi := b.ind.comp_embedding (⟨v,hv⟩ : Fin 3 ↪ Fin 4)
  have heq : ![b (v 0), b (v 1), b (v 2)] = b ∘ (⟨v,hv⟩ : Fin 3 ↪ Fin 4) := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact hi

private theorem metric_on_triangle {f : E3 →ᵃ[ℝ] E2} {a b c : E3}
    (h : FacetIsometry f a b c) :
    ∀ x ∈ convexHull ℝ ({a,b,c} : Set E3), ∀ y ∈ convexHull ℝ ({a,b,c} : Set E3),
      dist (f x) (f y) = dist x y :=
  fun x hx y hy => h x (convexHull_subset_affineSpan _ hx) y (convexHull_subset_affineSpan _ hy)

/-- Every genuine Euclidean tetrahedron can be unfolded along the three edges of one base. -/
theorem affine_basis_has_unfolding (b : AffineBasis (Fin 4) ℝ E3) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (range b)) := by
  have h012 := basis_triangle_noncollinear b ![0,1,2] (by decide)
  have h013 := basis_triangle_noncollinear b ![0,1,3] (by decide)
  have h123 := basis_triangle_noncollinear b ![1,2,3] (by decide)
  have h203 := basis_triangle_noncollinear b ![2,0,3] (by decide)
  obtain ⟨t⟩ := exists_outward_tetrahedron_placements (b 0) (b 1) (b 2) (b 3) h012 h013 h123 h203
  apply unfolding_of_indexed_placements b (netMap t.bc.map t.ca.map t.ab.map t.base)
  · intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl
    · change ∀ x ∈ tetraFacet b 0, ∀ y ∈ tetraFacet b 0, dist (t.bc.map x) (t.bc.map y) = dist x y
      simpa only [tetraFacet_zero] using metric_on_triangle t.bc.isometric
    · change ∀ x ∈ tetraFacet b 1, ∀ y ∈ tetraFacet b 1, dist (t.ca.map x) (t.ca.map y) = dist x y
      simpa only [tetraFacet_one] using metric_on_triangle t.ca.isometric
    · change ∀ x ∈ tetraFacet b 2, ∀ y ∈ tetraFacet b 2, dist (t.ab.map x) (t.ab.map y) = dist x y
      simpa only [tetraFacet_two] using metric_on_triangle t.ab.isometric
    · change ∀ x ∈ tetraFacet b 3, ∀ y ∈ tetraFacet b 3, dist (t.base x) (t.base y) = dist x y
      simpa only [tetraFacet_three] using metric_on_triangle t.metric
  · intro i hi k hki hk
    fin_cases i <;> fin_cases k <;> first
      | exact (hi rfl).elim
      | exact (hki rfl).elim
      | exact (hk rfl).elim
      | exact t.ab.first
      | exact t.ab.second
      | exact t.bc.first
      | exact t.bc.second
      | exact t.ca.first
      | exact t.ca.second
  · exact netMap_disjoint b t.base t.metric t.positiveAB t.ab t.bc t.ca

/-- The registered four-vertex hypothesis, with its two original geometric assumptions. -/
theorem tetrahedron_unfolds : ∀ S : Finset E3,
    S.card = 4 →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset E3) : Set E3)) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
  intro S hcard hzero _
  exact unfolding_of_four_vertices affine_basis_has_unfolding S hcard ⟨0,hzero⟩

end DurerFleet

/-- The tetrahedral case in the registered reduction of Shephard's problem. -/
theorem OMA.solution : OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1.H1 :=
  DurerFleet.tetrahedron_unfolds
