import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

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
