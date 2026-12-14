import Midpoint
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology

/-! Closedness of the actual W160Subdivision.Covers predicate. This avoids
constructing a signed barycentric coordinate matrix for every donor simplex. -/
namespace W160CoversUnion

open Set
open scoped BigOperators
open W160Subdivision

variable {I X D : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Finite D]

noncomputable def blend (v : I → X → ℝ) (a : I → ℝ) (x : X) : ℝ :=
  ∑ i, a i * v i x

omit [DecidableEq I] [Nonempty I] in
theorem continuous_blend (v : I → X → ℝ) : Continuous (blend v) := by
  unfold blend
  fun_prop

omit [DecidableEq I] [Nonempty I] in
theorem closed_covers (v : I → X → ℝ) : IsClosed {w | Covers v w} := by
  have he : blend v '' stdSimplex ℝ I = {w | Covers v w} := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha.1, ha.2, fun _ => rfl⟩
    · rintro ⟨a, ha, h1, hw⟩
      exact ⟨a, ⟨ha, h1⟩, funext hw⟩
  rw [← he]
  exact ((isCompact_stdSimplex ℝ I).image (continuous_blend v)).isClosed

omit [DecidableEq I] [Nonempty I] in
theorem closed_union (donor : D → I → X → ℝ) :
    IsClosed {w | ∃ d, Covers (donor d) w} := by
  have h : {w | ∃ d, Covers (donor d) w} = ⋃ d, {w | Covers (donor d) w} := by
    ext w
    simp
  rw [h]
  exact isClosed_iUnion_of_finite fun d => closed_covers (donor d)

/-- A continuous map of all positive normalized source coefficients into a
finite union of donor simplices also maps the entire source into this union. -/
omit [DecidableEq I] in
theorem boundary (f : (I → ℝ) → X → ℝ) (hf : Continuous f)
    (donor : D → I → X → ℝ)
    (hpos : ∀ a : I → ℝ, (∀ i, 0 < a i) → (∑ i, a i) = 1 → ∃ d, Covers (donor d) (f a))
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (h1 : (∑ i, a i) = 1) :
    ∃ d, Covers (donor d) (f a) := by
  let b : stdSimplex ℝ I := stdSimplex.barycenter
  have hb (i : I) : 0 < b.val i := by
    change 0 < (Fintype.card I : ℝ)⁻¹
    positivity
  have hb1 : (∑ i, b.val i) = 1 := b.property.2
  let S := f ⁻¹' {w | ∃ d, Covers (donor d) w}
  have hc : IsClosed S := (closed_union donor).preimage hf
  have hi : openSegment ℝ a b.val ⊆ S := by
    rintro _ ⟨t, u, ht, hu, htu, rfl⟩
    apply hpos
    · intro i
      change 0 < t * a i + u * b.val i
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (ha i)) (mul_pos hu (hb i))
    · change (∑ i, (t * a i + u * b.val i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hb1, mul_one, mul_one]
      exact htu
  exact (closure_minimal hi hc) (segment_subset_closure_openSegment (left_mem_segment ℝ a b.val))

end W160CoversUnion
