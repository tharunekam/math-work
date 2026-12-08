import PhysicalDiagonalCharge
import EvenDiagonalFilter

namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

/-- Opposite triple 15-corners are impossible on a residue-four board with exactly ten holes. -/
theorem even_four_opposite {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (nw3 : (zoneHoles n (BoardHoles n F) .nw).card=3)
    (se3 : (zoneHoles n (BoardHoles n F) .se).card=3) : False := by
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have low (u v : Bool) : 2≤c (cornerZone u v) := by
    have sub := Finset.card_le_card (zone_contains_registered large H u v)
    rw [actualCorner_card (by omega)] at sub
    exact Nat.le_trans (each u v) sub
  have b : 2≤c .ne := low false true
  have cc : 2≤c .sw := low true false
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card :=
    actual_perimeter n H
  change c .nw=3 at nw3
  change c .se=3 at se3
  change H.card=10 at total
  have ne2 : c .ne=2 := by omega
  have sw2 : c .sw=2 := by omega
  have west : c .west=0 := by omega
  have east : c .east=0 := by omega
  have north : c .north=0 := by omega
  have south : c .south=0 := by omega
  obtain ⟨a,av,A⟩ := indexed_triple (by omega) pack false false (each false false) nw3
  obtain ⟨t,tv,T⟩ := indexed_triple (by omega) pack true true (each true true) se3
  obtain ⟨b,bv,B⟩ := classified_corner (by omega) pack false true (each false true) ne2
  obtain ⟨c,cv,C⟩ := classified_corner (by omega) pack true false (each true false) sw2
  have first := corner_flags large av cv bv pack false false A C B west north
  have second := corner_flags large tv bv cv pack true true T B C east south
  have nflags : nw (n%6) a b c=true := by simpa only [nw,Bool.and_eq_true_iff] using first
  have sflags : se (n%6) t b c=true := by simpa only [se,Bool.and_eq_true_iff] using second
  have exacts := exact_four (F:=F) (by omega) total av bv cv tv
    (fun p hp => by
      have small := (point_bounds.1 ⟨a,av⟩).2.2 p hp
      exact (A p.1 small.1 p.2 small.2).mpr hp)
    (fun p hp => by
      have small := (point_bounds.2 ⟨b,bv⟩).2.2 p hp
      exact (B p.1 small.1 p.2 small.2).mpr ((pair_pattern bv _ _).mp hp))
    (fun p hp => by
      have small := (point_bounds.2 ⟨c,cv⟩).2.2 p hp
      exact (C p.1 small.1 p.2 small.2).mpr ((pair_pattern cv _ _).mp hp))
    (fun p hp => by
      have small := (point_bounds.1 ⟨t,tv⟩).2.2 p hp
      exact (T p.1 small.1 p.2 small.2).mpr hp)
  have signed := signature_of_holes pack (physicalFour n a b c t) exacts.1 exacts.2
  rw [reduce_four large av bv cv tv,fourth] at signed
  rw [fourth] at nflags sflags
  exact no_even_diagonal av tv bv cv nflags sflags (by simpa [physicalBoard] using signed)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.even_four_opposite
