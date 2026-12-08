import EvenFourOpposite
import EvenFourAdjacent
import CornerSymmetry
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical

private theorem turn_false (s : Bool) : turn s false=s := by cases s <;> rfl
private theorem turn_true (s : Bool) : turn s true=(!s) := by cases s <;> rfl

/-- In the four-modulo-six case at most one of the four corners can contain
three holes. The corners are the actual disjoint 15-squares of the packing. -/
theorem unique_triple_four {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t) (s t : Bool)
    (triple : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=3) :
    (zoneHoles n (BoardHoles n F) (cornerZone s (!t))).card≠3 ∧
    (zoneHoles n (BoardHoles n F) (cornerZone (!s) t)).card≠3 ∧
    (zoneHoles n (BoardHoles n F) (cornerZone (!s) (!t))).card≠3 := by
  let G := mapPacking (frame n s t) F
  have gpack : IsPacking n G := framed_packing s t pack
  obtain ⟨size,smaller,zones⟩ := reflected_counts large s t F
  have gsize : (BoardHoles n G).card=10 := size.trans total
  have glower (a b : Bool) : 2≤cornerCount n (BoardHoles n G) a b :=
    (smaller a b).symm ▸ each (turn s a) (turn t b)
  have nw : (zoneHoles n (BoardHoles n G) .nw).card=3 := by
    simpa only [turn_false] using (zones false false).trans (by simpa only [turn_false] using triple)
  constructor
  · intro right
    have ne : (zoneHoles n (BoardHoles n G) .ne).card=3 :=
      (zones false true).trans (by simpa only [turn_false,turn_true] using right)
    exact even_four_adjacent large fourth gpack gsize glower nw ne
  constructor
  · intro below
    have sw : (zoneHoles n (BoardHoles n G) .sw).card=3 :=
      (zones true false).trans (by simpa only [turn_false,turn_true] using below)
    obtain ⟨sizeT,smallT,zoneT⟩ := transposed_counts large G
    exact even_four_adjacent large fourth (transpose_packing gpack) (sizeT.trans gsize)
      (fun a b=>(smallT a b).symm ▸ glower b a) ((zoneT false false).trans nw) ((zoneT false true).trans sw)
  · intro opposite
    have se : (zoneHoles n (BoardHoles n G) .se).card=3 :=
      (zones true true).trans (by simpa only [turn_true] using opposite)
    exact even_four_opposite large fourth gpack gsize glower nw se

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.unique_triple_four
