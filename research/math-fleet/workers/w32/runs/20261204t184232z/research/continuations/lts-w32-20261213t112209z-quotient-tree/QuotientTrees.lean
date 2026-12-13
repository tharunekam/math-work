import Mathlib

namespace Fleet661

/-- Algebraic transport of a delayed digit through two adjacent radix weights. -/
theorem quotientTree_delayedDigit {R : Type*} [CommRing R]
    (h g w w' u v : R) (hw : h * w' = g * w) :
    (u + h * v) * w' = u * w' + (g * v) * w := by
  calc
    (u + h * v) * w' = u * w' + v * (h * w') := by ring
    _ = u * w' + (g * v) * w := by rw [hw]; ring

theorem quotientTree_adjacentTransport {R : Type*} [CommRing R]
    (h g w w' c u v : R) (hw : h * w' = g * w) :
    c * w + (u + h * v) * w' = (c + g * v) * w + u * w' := by
  rw [quotientTree_delayedDigit h g w w' u v hw]
  ring

theorem quotientTree_differenceLinearization {R : Type*} [CommRing R]
    (a b h x y : R) :
    (a + h * x) - (b + h * y) = (a - b) + h * (x - y) := by
  ring

theorem quotientTree_reducedDifference {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (h a b x y : R) (hh : f h = 0) :
    f ((a + h * x) - (b + h * y)) = f a - f b := by
  simp [hh]

theorem quotientTree_branchSeparated {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (h a b c d x y z t : R) (hh : f h = 0)
    (hd : f a - f b ≠ f c - f d) :
    (a + h * x) - (b + h * y) ≠ (c + h * z) - (d + h * t) := by
  intro e
  apply hd
  simpa [hh] using congrArg f e

theorem quotientTree_fixedPinCard {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) {b : G} (hb : b ∈ B) :
    A.card ≤ ((A ×ˢ B).image fun p : G × G => p.1 - p.2).card := by
  classical
  have hi : Function.Injective (fun a : G => a - b) := by
    intro x y h
    calc
      x = (x - b) + b := (sub_add_cancel x b).symm
      _ = (y - b) + b := by rw [h]
      _ = y := sub_add_cancel y b
  calc
    A.card = (A.image fun a => a - b).card :=
      (Finset.card_image_of_injective A hi).symm
    _ ≤ ((A ×ˢ B).image fun p : G × G => p.1 - p.2).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

end Fleet661
