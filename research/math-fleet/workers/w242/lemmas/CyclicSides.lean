import BasePlacement
import FacetNonoverlap
import RayPerimeter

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
