prelude
import WitegCapacityForm
import WitegFractionRat
import WitegRefinedTagMass

/-! The executable tag capacity has the rational value used in the residual
abundance theorem for the actual stripped successors. -/
namespace WitegForest

open WitegSixSlabFloor WitegRefinedPrices WitegTagCancellation

private theorem product_map (xs : List Nat) (f : Nat → Fraction) (g : Nat → Rat)
    (eq : ∀ q ∈ xs, Fraction.value (f q) = g q) :
    Fraction.ratProduct (xs.map f) = product g xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons, Fraction.ratProduct, product, eq q (by simp),
      ih (fun t ht => eq t (List.mem_cons_of_mem _ ht))]

theorem capacity_value (c : Config) {tags : List Nat} {L : Nat} (hL : 2 ≤ L)
    (positive : ∀ q ∈ tags, 0 < q) :
    Fraction.value (capacity c L tags) = product (cost tags (fun q =>
      max (max L (2*q-1)) (tagFloor L c.Z c.w tags (WitegDonorFilter.permitted c.w) q))) tags := by
  let f := fun q => max (max L (2*q-1)) (tagFloor L c.Z c.w tags (WitegDonorFilter.permitted c.w) q)
  have flo (q : Nat) : 2 ≤ f q :=
    Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
  rw [capacity_eq_proved_floors c L tags positive]
  change Fraction.value (Fraction.product (tags.map fun q => ceiling (f q))) = product (cost tags f) tags
  rw [Fraction.value_product]
  · apply product_map
    intro q hq
    simp only [cost, if_pos hq, Nat.max_eq_right (flo q), Fraction.value_eq_div, ceiling, cap]
  · intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    change 0 < f q - 1
    have := flo q
    omega

end WitegForest
