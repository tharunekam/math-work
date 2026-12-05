import PinInsertion
import TwoRegularPolygons

namespace Erdos132.TwoRegularPolygonsCenter

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (polygon chart polygon_circle polygon_card)
open Erdos132.PinInsertion (pin)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- The center has only the two ring radii as incident distances. -/
theorem pin_le_two {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (pin (polygon n c a ha ∪ polygon m c b hb) (chart c)).card ≤ 2 := by
  classical
  have sub : pin (polygon n c a ha ∪ polygon m c b hb) (chart c) ⊆
      ({‖a‖, ‖b‖} : Finset ℝ) := by
    intro d hd
    obtain ⟨x,hx,len⟩ := mem_image.mp hd
    rcases mem_union.mp hx with xa|xb
    · rw [← len,polygon_circle n c a ha x xa]
      simp
    · rw [← len,polygon_circle m c b hb x xb]
      simp
  exact (card_le_card sub).trans (by
    by_cases eq : ‖a‖ = ‖b‖ <;> simp [eq])

/-- The actual cardinality is the sum of the two polygon orders plus one. -/
theorem card_with_center {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    ((polygon n c a ha ∪ polygon m c b hb) ∪ {chart c}).card = n+m+1 := by
  classical
  have rings : Disjoint (polygon n c a ha) (polygon m c b hb) := by
    apply disjoint_left.mpr
    intro x xa xb
    exact radii ((polygon_circle n c a ha x xa).symm.trans (polygon_circle m c b hb x xb))
  have outside : Disjoint (polygon n c a ha ∪ polygon m c b hb) ({chart c} : Finset Plane) := by
    apply disjoint_left.mpr
    intro x hx hc
    have eq : x = chart c := mem_singleton.mp hc
    rcases mem_union.mp hx with xa|xb
    · have h := polygon_circle n c a ha x xa
      rw [eq,dist_self] at h
      exact (norm_ne_zero_iff.mpr ha) h.symm
    · have h := polygon_circle m c b hb x xb
      rw [eq,dist_self] at h
      exact (norm_ne_zero_iff.mpr hb) h.symm
  rw [card_union_of_disjoint outside,card_union_of_disjoint rings,polygon_card,polygon_card,card_singleton]

/-- Optional center: uniform linear rare-distance bound, for all positive
orders, phases and distinct positive radii. -/
theorem all_orders_center {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    n+m+1 ≤ 20*(rareDistances ((polygon n c a ha ∪ polygon m c b hb) ∪ {chart c})).card+71 := by
  have bound := Erdos132.TwoRegularPolygons.all_orders (n := n) (m := m) c a b ha hb radii
  have transfer := Erdos132.PinInsertion.rare_loss (polygon n c a ha ∪ polygon m c b hb) (chart c)
  have two := pin_le_two (n := n) (m := m) c a b ha hb
  omega

/-- Divergence in the actual number of sites, including the center. -/
theorem divergence_center (k : ℕ) {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖)
    (large : 20*k+71 ≤ ((polygon n c a ha ∪ polygon m c b hb) ∪ {chart c}).card) :
    k ≤ (rareDistances ((polygon n c a ha ∪ polygon m c b hb) ∪ {chart c})).card := by
  rw [card_with_center c a b ha hb radii] at large
  have bound := all_orders_center (n := n) (m := m) c a b ha hb radii
  omega

end Erdos132.TwoRegularPolygonsCenter

#print axioms Erdos132.TwoRegularPolygonsCenter.pin_le_two
#print axioms Erdos132.TwoRegularPolygonsCenter.card_with_center
#print axioms Erdos132.TwoRegularPolygonsCenter.all_orders_center
#print axioms Erdos132.TwoRegularPolygonsCenter.divergence_center
