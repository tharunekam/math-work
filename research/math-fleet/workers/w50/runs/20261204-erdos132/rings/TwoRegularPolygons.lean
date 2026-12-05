import RegularChordPhases
import PhysicalChordLists
import RegularOrderedBounds
import RegularRingDifference
import RegularRingGeneric

namespace Erdos132.TwoRegularPolygons

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.RegularRingCoordinates (polygon)
open Erdos132.RegularChordOrder (count)
open Erdos132.RingSquaredSpectra (squares)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PhysicalChordSpectra (cross_to_order internal_to_order internal_real_parts model_cross_real_parts)
open Erdos132.RegularOrderedBounds (disjoint_sides twice_union)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem radius_ne (P : Model) : ‖P.outerScale‖ ≠ ‖P.base‖ := by
  intro eq
  have magn : ‖P.base‖*P.ratio = ‖P.base‖ := by
    simpa [Model.outerScale,norm_mul,P.phase_unit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.ratio_pos] using eq
  exact P.unequal (mul_left_cancel₀ (norm_ne_zero_iff.mpr P.base_ne) (magn.trans (mul_one _).symm))

private theorem outer_id (P : Model) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    squares (spectrum (P.outer n)) = Erdos132.RegularChordOrder.internalSpectrum n ‖P.outerScale‖ :=
  internal_to_order n P.center P.outerScale P.outer_ne (internal_real_parts n hn)

private theorem inner_id (P : Model) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    squares (spectrum (P.inner n)) = Erdos132.RegularChordOrder.internalSpectrum n ‖P.base‖ :=
  internal_to_order n P.center P.base P.base_ne (internal_real_parts n hn)

private theorem divisible_aligned (P : Model) {n m p : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hp : p ≤ 1) (large : 2*m ≤ n)
    (cross_id : squares (Erdos132.TwoRingGeometry.crossSpectrum (P.outer n) (P.inner m)) =
      Erdos132.RegularChordOrder.crossSpectrum n p ‖P.outerScale‖ ‖P.base‖) :
    n+m ≤ 20*(rareDistances (P.outer n ∪ P.inner m)).card+30 := by
  have hr := norm_pos_iff.mpr P.outer_ne
  have hs := norm_pos_iff.mpr P.base_ne
  have bound := Erdos132.RegularRingDifference.squared_symmetric_card P n m large
  dsimp only at bound
  rw [outer_id P n hn,cross_id,←card_union_of_disjoint (disjoint_sides _ _)] at bound
  apply Erdos132.CyclicChordRecurrence.divisible_case large _ _
    (Erdos132.RegularOrderedBounds.internal_cross hn hp hr hs (radius_ne P)) bound
  · exact (Erdos132.RegularChordOrder.internal_card hn hr).ge
  · rw [Erdos132.RegularChordOrder.cross_card hn hp hr hs]
    exact (Erdos132.RegularChordOrder.count_between n p hp).1

private theorem equal_aligned (P : Model) {n p : ℕ} [NeZero n]
    (hn : 2 ≤ n) (hp : p ≤ 1)
    (cross_id : squares (Erdos132.TwoRingGeometry.crossSpectrum (P.outer n) (P.inner n)) =
      Erdos132.RegularChordOrder.crossSpectrum n p ‖P.outerScale‖ ‖P.base‖) :
    n+n ≤ 20*(rareDistances (P.outer n ∪ P.inner n)).card+30 := by
  have hr := norm_pos_iff.mpr P.outer_ne
  have hs := norm_pos_iff.mpr P.base_ne
  have unionRare := Erdos132.RegularRingDifference.squared_internal_union P n n
  dsimp only at unionRare
  rw [outer_id P n hn,inner_id P n hn,cross_id] at unionRare
  apply Erdos132.CyclicChordRecurrence.equal_case
    (Erdos132.RegularChordOrder.internal_card hn hr) (Erdos132.RegularChordOrder.internal_card hn hs)
    (twice_union _ _) (Erdos132.RegularOrderedBounds.internal_internal hn hr hs (radius_ne P)) _ unionRare
  rw [Erdos132.RegularChordOrder.cross_card hn hp hr hs]
  exact (Erdos132.RegularChordOrder.count_between n p hp).2

/-- All positive polygon orders, all relative rotations and arbitrary
distinct radii. The order-n polygon is the one with at least as many sites. -/
theorem model_all (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (mn : m ≤ n) :
    n+m ≤ 20*(rareDistances (P.outer n ∪ P.inner m)).card+30 := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hn : 2 ≤ n
  · by_cases divides : m ∣ n
    · by_cases exceptional : P.phase^(2*n) = 1
      · obtain ⟨p,hp,phase⟩ := model_cross_real_parts P n m divides exceptional
        have ids := cross_to_order P n m p phase
        by_cases same : m = n
        · subst m
          exact equal_aligned P hn hp ids
        · obtain ⟨k,nk⟩ := divides
          have k2 : 2 ≤ k := by
            by_contra! small
            have upper := Nat.mul_le_mul_left m (show k ≤ 1 by omega)
            rw [←nk,Nat.mul_one] at upper
            omega
          have large : 2*m ≤ n := by
            rw [nk,Nat.mul_comm 2 m]
            exact Nat.mul_le_mul_left m k2
          exact divisible_aligned P hn hp large ids
      · have rot : P.phase^(2*n.lcm m) ≠ 1 := by simpa only [Nat.lcm_eq_left divides] using exceptional
        have quarter := (Erdos132.RegularRingGeneric.model_quarter P mn rot).2
        omega
    · have smaller : m < n := by
        by_contra! ne
        have same : m=n := le_antisymm mn ne
        exact divides (same ▸ dvd_refl n)
      have fifths := Erdos132.RegularRingRarity.model_two_fifths P smaller divides
      omega
  · omega

private theorem ordered {n m : ℕ} [NeZero n] [NeZero m] (mn : m ≤ n)
    (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    n+m ≤ 20*(rareDistances (polygon n c a ha ∪ polygon m c b hb)).card+30 := by
  obtain ⟨P,hA,hB⟩ := Erdos132.RegularRingCross.exists_polygon_model n m c a b ha hb radii
  simpa only [hA,hB] using model_all P n m mn

/-- Uniform rare-distance count for any two full concentric regular polygons.
Either polygon may have more vertices or the larger radius. -/
theorem all_orders {n m : ℕ} [NeZero n] [NeZero m]
    (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    n+m ≤ 20*(rareDistances (polygon n c a ha ∪ polygon m c b hb)).card+30 := by
  rcases le_total m n with mn|nm
  · exact ordered mn c a b ha hb radii
  · simpa only [add_comm m n,Finset.union_comm (polygon m c b hb)] using
      ordered nm c b a hb ha radii.symm

/-- The number of rare distances tends to infinity uniformly on this family.
A threshold for k different realized rare distances is 20*k+30 sites. -/
theorem divergence (k : ℕ) {n m : ℕ} [NeZero n] [NeZero m]
    (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖)
    (large : 20*k+30 ≤ n+m) :
    k ≤ (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card := by
  have bound := all_orders (n := n) (m := m) c a b ha hb radii
  omega

end Erdos132.TwoRegularPolygons
#print axioms Erdos132.TwoRegularPolygons.model_all
#print axioms Erdos132.TwoRegularPolygons.all_orders
#print axioms Erdos132.TwoRegularPolygons.divergence
