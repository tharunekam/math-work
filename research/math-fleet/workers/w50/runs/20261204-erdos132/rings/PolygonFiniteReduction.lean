import TwoRegularPolygons
import SmallRingCatalogue

namespace Erdos132.PolygonFiniteReduction

open Finset Erdos132.RegularRingCross
open Erdos132.PhysicalChordSpectra (model_cross_real_parts internal_real_parts cross_to_order internal_to_order)
open Erdos132.RegularRingCoordinates (polygon)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A putative counterexample with at least five sites must belong to the
70 order/phase strata of the finite calculation. -/
theorem necessary (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (order : m ≤ n)
    (sites : 5 ≤ n+m) (poor : (rareDistances (P.outer n ∪ P.inner m)).card ≤ 1) :
    Erdos132.SmallRingCatalogue.allowed n m ∧ P.phase^(2*n)=1 := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 2 ≤ n := by omega
  have divides : m ∣ n := by
    by_contra notDiv
    have smaller : m < n := by
      by_contra! reverse
      have equal := le_antisymm order reverse
      exact notDiv (equal ▸ dvd_refl n)
    have many := Erdos132.RegularRingRarity.model_two_fifths P smaller notDiv
    omega
  have exceptional : P.phase^(2*n)=1 := by
    by_contra regular
    have generic : P.phase^(2*n.lcm m) ≠ 1 := by simpa only [Nat.lcm_eq_left divides] using regular
    have many := (Erdos132.RegularRingGeneric.model_quarter P order generic).2
    omega
  refine ⟨?_,exceptional⟩
  by_cases eq : n=m
  · have bound := Erdos132.TwoRegularPolygons.model_all P n m order
    exact ⟨by omega,by omega,hm,order,divides,sites,Or.inl eq⟩
  · obtain ⟨k,nk⟩ := divides
    have k2 : 2 ≤ k := by
      by_contra! low
      have less := Nat.mul_le_mul_left m (show k ≤ 1 by omega)
      rw [←nk,Nat.mul_one] at less
      omega
    have large : 2*m ≤ n := by
      rw [nk,Nat.mul_comm 2 m]
      exact Nat.mul_le_mul_left m k2
    have divides' : m ∣ n := ⟨k,nk⟩
    obtain ⟨p,hp,phases⟩ := model_cross_real_parts P n m divides' exceptional
    have cross := cross_to_order P n m p phases
    have within := internal_to_order n P.center P.outerScale P.outer_ne (internal_real_parts n hn)
    change Erdos132.RingSquaredSpectra.squares (Erdos132.TwoRingGeometry.spectrum (P.outer n)) = _ at within
    have physical := Erdos132.RegularRingDifference.squared_symmetric_card P n m large
    dsimp only at physical
    rw [within,cross,←card_union_of_disjoint (Erdos132.RegularOrderedBounds.disjoint_sides _ _)] at physical
    have hr := norm_pos_iff.mpr P.outer_ne
    have hs := norm_pos_iff.mpr P.base_ne
    have ne : ‖P.outerScale‖ ≠ ‖P.base‖ := by
      intro radius
      have same : ‖P.base‖*P.ratio = ‖P.base‖ := by
        simpa [Model.outerScale,norm_mul,P.phase_unit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.ratio_pos]
          using radius
      exact P.unequal (mul_left_cancel₀ (norm_ne_zero_iff.mpr P.base_ne) (same.trans (mul_one _).symm))
    have mismatch := Erdos132.RegularOrderedBounds.internal_cross hn hp hr hs ne
    dsimp only at mismatch
    rw [Erdos132.RegularChordOrder.internal_card hn hr,Erdos132.RegularChordOrder.cross_card hn hp hr hs] at mismatch
    have lo := (Erdos132.RegularChordOrder.count_between n p hp).1
    exact ⟨by omega,by omega,hm,order,divides',sites,Or.inr (by omega)⟩

end Erdos132.PolygonFiniteReduction
#print axioms Erdos132.PolygonFiniteReduction.necessary
