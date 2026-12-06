import RingInternalRare
import RingSquaredSpectra
import RegularRingCross

namespace Erdos132.RegularRingDifference

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.TwoRingGeometry (spectrum cross crossSpectrum)
open Erdos132.RingInternalRare (cross_spectrum_comm cross_count_comm)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem internal_union (P : Model) (n m : ℕ) [NeZero n] [NeZero m] :
    (spectrum (P.outer n) ∪ spectrum (P.inner m)).card ≤
      (crossSpectrum (P.outer n) (P.inner m)).card+(rareDistances (P.outer n∪P.inner m)).card :=
  Erdos132.RingInternalRare.internal_union_bound (Erdos132.RegularRingCoordinates.chart P.center)
    (Erdos132.RegularRingCoordinates.chart P.center) ‖P.outerScale‖ ‖P.base‖
    (Erdos132.RegularRingCoordinates.polygon_circle n P.center P.outerScale P.outer_ne)
    (Erdos132.RegularRingCoordinates.polygon_circle m P.center P.base P.base_ne)

theorem internal_only (P : Model) (n m : ℕ) [NeZero n] [NeZero m] :
    (spectrum (P.outer n) ∪ spectrum (P.inner m)) \ crossSpectrum (P.outer n) (P.inner m) ⊆
      rareDistances (P.outer n ∪ P.inner m) :=
  Erdos132.RingInternalRare.internal_difference (Erdos132.RegularRingCoordinates.chart P.center)
    (Erdos132.RegularRingCoordinates.chart P.center) ‖P.outerScale‖ ‖P.base‖
    (Erdos132.RegularRingCoordinates.polygon_circle n P.center P.outerScale P.outer_ne)
    (Erdos132.RegularRingCoordinates.polygon_circle m P.center P.base P.base_ne)

/-- In a 2:1 or larger order ratio, any cross chord not realized in the
larger polygon has at most m internal and 2m cross occurrences. -/
theorem cross_absent_outer (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (large : 2*m ≤ n)
    {d : ℝ} (seen : d ∈ crossSpectrum (P.outer n) (P.inner m)) (absent : d ∉ spectrum (P.outer n)) :
    d ∈ rareDistances (P.outer n ∪ P.inner m) := by
  have mc : n.gcd m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.gcd_dvd_right n m)
  have nc := Erdos132.RegularRingCoordinates.polygon_card n P.center P.outerScale P.outer_ne
  change (P.outer n).card = n at nc
  have upper : (cross (P.inner m) (P.outer n) d).card ≤ (P.outer n).card := by
    rw [cross_count_comm (P.inner m) (P.outer n),nc]
    exact (P.cross_fiber_bound n m d).trans ((Nat.mul_le_mul_left 2 mc).trans large)
  have reverse : d ∈ crossSpectrum (P.inner m) (P.outer n) := by
    rw [cross_spectrum_comm (P.inner m) (P.outer n)]
    exact seen
  have h := Erdos132.TwoRingGeometry.cross_rare (P.disjoint n m).symm
    (Erdos132.RegularRingCoordinates.chart P.center) ‖P.base‖
    (Erdos132.RegularRingCoordinates.polygon_circle m P.center P.base P.base_ne)
    reverse absent upper
  simpa only [Finset.union_comm (P.inner m) (P.outer n)] using h

/-- Both sides of the symmetric difference between the outer and the cross
length lists consist of rare distances when 2m ≤ n. -/
theorem symmetric_difference (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (large : 2*m ≤ n) :
    let X := spectrum (P.outer n)
    let Y := crossSpectrum (P.outer n) (P.inner m)
    (X \ Y) ∪ (Y \ X) ⊆ rareDistances (P.outer n∪P.inner m) := by
  classical
  dsimp only
  intro d hd
  rcases mem_union.mp hd with outer|out
  · obtain ⟨own,missing⟩ := mem_sdiff.mp outer
    exact internal_only P n m (mem_sdiff.mpr ⟨mem_union_left _ own,missing⟩)
  · obtain ⟨seen,missing⟩ := mem_sdiff.mp out
    exact cross_absent_outer P n m large seen missing

theorem symmetric_card (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (large : 2*m ≤ n) :
    let X := spectrum (P.outer n)
    let Y := crossSpectrum (P.outer n) (P.inner m)
    (X \ Y).card + (Y \ X).card ≤ (rareDistances (P.outer n∪P.inner m)).card := by
  classical
  let X := spectrum (P.outer n)
  let Y := crossSpectrum (P.outer n) (P.inner m)
  have disjoint : Disjoint (X\Y) (Y\X) := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)
  change (X\Y).card+(Y\X).card ≤ _
  rw [←card_union_of_disjoint disjoint]
  exact card_le_card (symmetric_difference P n m large)

/-- The recurrence uses squared chord values. Squaring the two physical
lists preserves both sides of their symmetric difference. -/
theorem squared_symmetric_card (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (large : 2*m ≤ n) :
    let X := Erdos132.RingSquaredSpectra.squares (spectrum (P.outer n))
    let Y := Erdos132.RingSquaredSpectra.squares (crossSpectrum (P.outer n) (P.inner m))
    (X \ Y).card+(Y \ X).card ≤ (rareDistances (P.outer n∪P.inner m)).card := by
  classical
  let A := P.outer n
  let B := P.inner m
  let X := spectrum A
  let Y := crossSpectrum A B
  have px := Erdos132.RingSquaredSpectra.spectrum_nonneg A
  have py := Erdos132.RingSquaredSpectra.cross_nonneg A B
  change (Erdos132.RingSquaredSpectra.squares X \ Erdos132.RingSquaredSpectra.squares Y).card+
    (Erdos132.RingSquaredSpectra.squares Y \ Erdos132.RingSquaredSpectra.squares X).card ≤ _
  rw [Erdos132.RingSquaredSpectra.difference_card X Y px py,
    Erdos132.RingSquaredSpectra.difference_card Y X py px]
  exact symmetric_card P n m large

theorem squared_internal_union (P : Model) (n m : ℕ) [NeZero n] [NeZero m] :
    let A := P.outer n
    let B := P.inner m
    (Erdos132.RingSquaredSpectra.squares (spectrum A) ∪ Erdos132.RingSquaredSpectra.squares (spectrum B)).card ≤
      (Erdos132.RingSquaredSpectra.squares (crossSpectrum A B)).card+(rareDistances (A∪B)).card := by
  classical
  let A := P.outer n
  let B := P.inner m
  change (Erdos132.RingSquaredSpectra.squares (spectrum A) ∪ Erdos132.RingSquaredSpectra.squares (spectrum B)).card ≤
      (Erdos132.RingSquaredSpectra.squares (crossSpectrum A B)).card+_
  rw [Erdos132.RingSquaredSpectra.union_card _ _ (Erdos132.RingSquaredSpectra.spectrum_nonneg A)
    (Erdos132.RingSquaredSpectra.spectrum_nonneg B),Erdos132.RingSquaredSpectra.card_squares _ 
      (Erdos132.RingSquaredSpectra.cross_nonneg A B)]
  exact internal_union P n m

end Erdos132.RegularRingDifference
#print axioms Erdos132.RegularRingDifference.internal_union
#print axioms Erdos132.RegularRingDifference.internal_only
#print axioms Erdos132.RegularRingDifference.cross_absent_outer
#print axioms Erdos132.RegularRingDifference.symmetric_difference
#print axioms Erdos132.RegularRingDifference.symmetric_card
#print axioms Erdos132.RegularRingDifference.squared_symmetric_card
#print axioms Erdos132.RegularRingDifference.squared_internal_union
