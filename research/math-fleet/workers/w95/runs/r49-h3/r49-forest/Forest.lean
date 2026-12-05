import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace Phantom167772161

/-- Product cancellation for a finite forest. Every internal vertex can charge its
upper weight to a different child's denominator. The remaining numerator
factors are indexed by the bottom vertices. -/
theorem forest_product_bound {ι G : Type*} [DecidableEq ι] [CommGroup G]
    [PartialOrder G] [IsOrderedMonoid G] (vertices internal : Finset ι)
    (sub : internal ⊆ vertices) (child : ι → ι)
    (child_mem : ∀ x ∈ internal, child x ∈ vertices)
    (distinct : Set.InjOn child (↑internal : Set ι))
    (upper denom : ι → G)
    (step : ∀ x ∈ internal, upper x ≤ denom (child x))
    (denom_one : ∀ x ∈ vertices, 1 ≤ denom x) :
    ∏ x ∈ vertices, (upper x / denom x) ≤ ∏ x ∈ vertices \ internal, upper x := by
  classical
  have image_mem : internal.image child ⊆ vertices := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact child_mem x hx
  have charge : ∏ x ∈ internal, upper x ≤ ∏ x ∈ vertices, denom x := by
    calc
      _ ≤ ∏ x ∈ internal, denom (child x) := Finset.prod_le_prod' step
      _ = ∏ y ∈ internal.image child, denom y := (Finset.prod_image distinct).symm
      _ ≤ ∏ x ∈ vertices, denom x :=
        Finset.prod_le_prod_of_subset_of_one_le' image_mem (fun x hx _ => denom_one x hx)
  rw [Finset.prod_div_distrib, div_le_iff_le_mul]
  calc
    _ = (∏ x ∈ vertices \ internal, upper x) * ∏ x ∈ internal, upper x :=
      (Finset.prod_sdiff sub).symm
    _ ≤ _ := mul_le_mul_right charge _

end Phantom167772161

#print axioms Phantom167772161.forest_product_bound
