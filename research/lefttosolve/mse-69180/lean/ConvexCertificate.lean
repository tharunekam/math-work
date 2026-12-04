import GoldenCertificate
import Mathlib.Analysis.Convex.Hull

namespace PerkelCertificate

section AffineSeparation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A half-space with an arbitrary convex subset retained on its boundary is convex. -/
theorem convex_halfspace_with_face (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ {x | 0 ≤ f x + c ∧ (f x + c = 0 → x ∈ C)} := by
  intro x hx y hy a b ha hb hab
  have he : f (a • x + b • y) + c = a * (f x + c) + b * (f y + c) := by
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      a * f x + b * f y + c = a * f x + b * f y + (a + b) * c := by rw [hab]; ring
      _ = a * (f x + c) + b * (f y + c) := by ring
  constructor
  · rw [he]
    exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · intro hz
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith only [hab, ha0]
      simpa [ha0, hb1] using hy.2 (by simpa [ha0, hb1] using hz)
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith only [hab, hb0]
      simpa [hb0, ha1] using hx.2 (by simpa [hb0, ha1] using hz)
    have hx0 : f x + c = 0 := by
      have hprod : a * (f x + c) = 0 := by
        rw [he] at hz
        nlinarith only [hz, mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      exact (mul_eq_zero.mp hprod).resolve_left ha0
    have hy0 : f y + c = 0 := by
      have hprod : b * (f y + c) = 0 := by
        rw [he] at hz
        nlinarith only [hz, mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      exact (mul_eq_zero.mp hprod).resolve_left hb0
    exact hC (hx.2 hx0) (hy.2 hy0) ha hb hab

/-- An exact support certificate controls the boundary of the entire occupied hull. -/
theorem hull_support_with_face (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    {S C : Set E} (hC : Convex ℝ C)
    (h : ∀ x ∈ S, 0 ≤ f x + c ∧ (f x + c = 0 → x ∈ C)) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ f x + c ∧ (f x + c = 0 → x ∈ C) :=
  convexHull_min h (convex_halfspace_with_face f c hC)

/-- Incident pieces can intersect only within the certified connector face. -/
theorem hull_inter_subset_joint (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    {S T C : Set E} (hC : Convex ℝ C)
    (hS : ∀ x ∈ S, 0 ≤ f x + c ∧ (f x + c = 0 → x ∈ C))
    (hT : ∀ x ∈ T, f x + c ≤ 0) :
    convexHull ℝ S ∩ convexHull ℝ T ⊆ C := by
  have ht : convexHull ℝ T ⊆ {x | f x ≤ -c} :=
    convexHull_min (by intro x hx; have := hT x hx; dsimp; linarith)
      (convex_halfSpace_le f.isLinear (-c))
  intro x hx
  have hs := hull_support_with_face f c hC hS x hx.1
  have hle := ht hx.2
  exact hs.2 (by dsimp at hle; linarith only [hs.1, hle])

/-- A weak support on one piece and a strict support on another imply disjoint hulls. -/
theorem hull_disjoint_of_support (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    {S T : Set E}
    (hS : ∀ x ∈ S, 0 ≤ f x + c)
    (hT : ∀ x ∈ T, f x + c < 0) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) := by
  have hs : convexHull ℝ S ⊆ {x | -c ≤ f x} :=
    convexHull_min (by intro x hx; have := hS x hx; dsimp; linarith)
      (convex_halfSpace_ge f.isLinear (-c))
  have ht : convexHull ℝ T ⊆ {x | f x < -c} :=
    convexHull_min (by intro x hx; have := hT x hx; dsimp; linarith)
      (convex_halfSpace_lt f.isLinear (-c))
  rw [Set.disjoint_left]
  intro x hx hy
  have hle : -c ≤ f x := hs hx
  have hlt : f x < -c := ht hy
  exact (not_lt_of_ge hle) hlt

end AffineSeparation

end PerkelCertificate
