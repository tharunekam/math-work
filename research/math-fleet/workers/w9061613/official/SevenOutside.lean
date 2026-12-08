import LargeNineComplete
namespace PentominoPhysicalZones
open PentominoNineHoles (Zone)
open PentominoHoleExclusions
open PentominoOrdinaryFrontier (all_certificates)
open OMA.S_oeis_a214294

theorem actual_perimeter (n : Nat) (H : Finset (Nat × Nat)) :
    let c := fun z => (zoneHoles n H z).card
    c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card := by
  simpa only [zone_card,Finset.length_toList] using PentominoNineHoles.perimeter_budget n H.toList

/-- Every individual 15-square leaves at least seven holes elsewhere on the
board. Otherwise its three neighbors use exactly six and the two outside
strips of the opposite corner are both clear. -/
theorem seven_outside_corner {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (each : ∀ s t,2≤cornerCount n (BoardHoles n F) s t) (s t : Bool) :
    (zoneHoles n (BoardHoles n F) (cornerZone s t)).card+7≤(BoardHoles n F).card := by
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have low (u v : Bool) : 2≤c (cornerZone u v) := by
    have sub := Finset.card_le_card (zone_contains_registered large H u v)
    rw [actualCorner_card (by omega)] at sub
    exact Nat.le_trans (each u v) sub
  have nw : 2≤c .nw := low false false
  have ne : 2≤c .ne := low false true
  have sw : 2≤c .sw := low true false
  have se : 2≤c .se := low true true
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card :=
    actual_perimeter n H
  change c (cornerZone s t)+7≤H.card
  by_contra bad
  cases s <;> cases t
  · change ¬c .nw+7≤H.card at bad
    apply contradictory_corner large pack each all_certificates true true
    · change c .se=2; omega
    · change c .ne=2; omega
    · change c .sw=2; omega
    · change c .east=0; omega
    · change c .south=0; omega
  · change ¬c .ne+7≤H.card at bad
    apply contradictory_corner large pack each all_certificates true false
    · change c .sw=2; omega
    · change c .nw=2; omega
    · change c .se=2; omega
    · change c .west=0; omega
    · change c .south=0; omega
  · change ¬c .sw+7≤H.card at bad
    apply contradictory_corner large pack each all_certificates false true
    · change c .ne=2; omega
    · change c .se=2; omega
    · change c .nw=2; omega
    · change c .east=0; omega
    · change c .north=0; omega
  · change ¬c .se+7≤H.card at bad
    apply contradictory_corner large pack each all_certificates false false
    · change c .nw=2; omega
    · change c .sw=2; omega
    · change c .ne=2; omega
    · change c .west=0; omega
    · change c .north=0; omega

theorem ten_corner_bound {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (total : (BoardHoles n F).card=10) (s t : Bool) :
    (zoneHoles n (BoardHoles n F) (cornerZone s t)).card≤3 := by
  have bound := seven_outside_corner large pack each s t
  omega

theorem eleven_corner_bound {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (total : (BoardHoles n F).card=11) (s t : Bool) :
    (zoneHoles n (BoardHoles n F) (cornerZone s t)).card≤4 := by
  have bound := seven_outside_corner large pack each s t
  omega

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.seven_outside_corner
#print axioms PentominoPhysicalZones.ten_corner_bound
#print axioms PentominoPhysicalZones.eleven_corner_bound
