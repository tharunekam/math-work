import RegularRingNormalization
import RingChordSpectrum
import RingRarityBudget

namespace Erdos132.RegularRingRarity

open Finset
open OMA.S_erdos_132 (rareDistances)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.RegularRingCoordinates (polygon chord)
open Erdos132.RegularRingCross (Model)
open Erdos132.RingChordSpectrum (offsets)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

/-- The ordinary spectrum of a physical regular m-gon contains at most
floor(m/2) distances, including the single possible antipodal chord. -/
theorem inner_spectrum_twice (m : ℕ) [NeZero m] (c a : ℂ) (ha : a ≠ 0) :
    2*(spectrum (polygon m c a ha)).card ≤ m := by
  classical
  have sub : spectrum (polygon m c a ha) ⊆ (offsets m).image (fun p : rootsOfUnity m ℂ => chord a p.val) := by
    intro d hd
    obtain ⟨p,hp,eq⟩ := mem_image.mp (Erdos132.RegularRingCoordinates.internal_spectrum_subset m c a ha hd)
    exact mem_image.mpr ⟨p,mem_erase.mpr ⟨(mem_erase.mp hp).1,mem_univ _⟩,eq⟩
  apply (Nat.mul_le_mul_left 2 (card_le_card sub)).trans
  exact Erdos132.RingChordSpectrum.twice_card (m:=m) (chord a) (fun p _ =>
    Erdos132.RegularRingCoordinates.chord_inverse a
      (Complex.norm_eq_one_of_mem_rootsOfUnity p.property))

theorem model_fifth (P : Model) {n m : ℕ} [NeZero n] [NeZero m]
    (larger : m < n) (notDiv : ¬m ∣ n) :
    n+m ≤ 5*(rareDistances (P.outer n ∪ P.inner m)).card := by
  have pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have cap := (Erdos132.RingRarityBudget.order_gaps larger pos notDiv).1
  exact Erdos132.RingRarityBudget.linear_fifth (I := m) larger pos notDiv
    (P.mass_bound n m cap) (le_refl _) (le_refl _)

theorem model_two_fifths (P : Model) {n m : ℕ} [NeZero n] [NeZero m]
    (larger : m < n) (notDiv : ¬m ∣ n) :
    2*(n+m) ≤ 5*(rareDistances (P.outer n ∪ P.inner m)).card := by
  have pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have cap := (Erdos132.RingRarityBudget.order_gaps larger pos notDiv).1
  have half := inner_spectrum_twice m P.center P.base P.base_ne
  change 2*(spectrum (P.inner m)).card ≤ m at half
  exact Erdos132.RingRarityBudget.linear_two_fifths larger pos notDiv
    (P.mass_bound_actual n m cap) (le_refl _) half

/-- The two-fifths bound allows arbitrary center, phases and unequal
positive radii, with both polygon orders of either parity. -/
theorem concentric_polygons {n m : ℕ} [NeZero n] [NeZero m]
    (larger : m < n) (notDiv : ¬m ∣ n)
    (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    2*(n+m) ≤ 5*(rareDistances (polygon n c a ha ∪ polygon m c b hb)).card := by
  obtain ⟨P,out,inn⟩ := Erdos132.RegularRingCross.exists_polygon_model n m c a b ha hb radii
  simpa only [out,inn] using model_two_fifths P larger notDiv

/-- Equivalently, at least two fifths of the actual number of sites are
distinct distances that occur on at most that many pairs. -/
theorem concentric_union {n m : ℕ} [NeZero n] [NeZero m]
    (larger : m < n) (notDiv : ¬m ∣ n)
    (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    2*(polygon n c a ha ∪ polygon m c b hb).card ≤
      5*(rareDistances (polygon n c a ha ∪ polygon m c b hb)).card := by
  obtain ⟨P,out,inn⟩ := Erdos132.RegularRingCross.exists_polygon_model n m c a b ha hb radii
  have disj := P.disjoint n m
  rw [out,inn] at disj
  rw [card_union_of_disjoint disj,Erdos132.RegularRingCoordinates.polygon_card,
    Erdos132.RegularRingCoordinates.polygon_card]
  exact concentric_polygons larger notDiv c a b ha hb radii

end Erdos132.RegularRingRarity

#print axioms Erdos132.RegularRingRarity.inner_spectrum_twice
#print axioms Erdos132.RegularRingRarity.model_fifth
#print axioms Erdos132.RegularRingRarity.model_two_fifths
#print axioms Erdos132.RegularRingRarity.concentric_polygons
#print axioms Erdos132.RegularRingRarity.concentric_union
