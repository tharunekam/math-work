import EvenFourOpposite
import EvenFourAdjacent
import CornerSymmetry
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical

private theorem turn_false (s : Bool) : turn s false=s := by cases s <;> rfl
private theorem turn_true (s : Bool) : turn s true=(!s) := by cases s <;> rfl

theorem unique_from_normal {n : Nat} (large : 30≤n)
    (normalized : ∀ {F : Finset (Finset (Nat × Nat))}, IsPacking n F → (BoardHoles n F).card=10 →
      (∀ a b,2≤cornerCount n (BoardHoles n F) a b) →
      (zoneHoles n (BoardHoles n F) .nw).card=3 →
      (zoneHoles n (BoardHoles n F) .ne).card≠3 ∧ (zoneHoles n (BoardHoles n F) .se).card≠3)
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
    exact (normalized gpack gsize glower nw).1 ne
  constructor
  · intro below
    have sw : (zoneHoles n (BoardHoles n G) .sw).card=3 :=
      (zones true false).trans (by simpa only [turn_false,turn_true] using below)
    obtain ⟨sizeT,smallT,zoneT⟩ := transposed_counts large G
    exact (normalized (transpose_packing gpack) (sizeT.trans gsize)
      (fun a b=>(smallT a b).symm ▸ glower b a) ((zoneT false false).trans nw)).1 ((zoneT false true).trans sw)
  · intro opposite
    have se : (zoneHoles n (BoardHoles n G) .se).card=3 :=
      (zones true true).trans (by simpa only [turn_true] using opposite)
    exact (normalized gpack gsize glower nw).2 se

theorem unique_triple_four {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t) (s t : Bool)
    (triple : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=3) :
    (zoneHoles n (BoardHoles n F) (cornerZone s (!t))).card≠3 ∧
    (zoneHoles n (BoardHoles n F) (cornerZone (!s) t)).card≠3 ∧
    (zoneHoles n (BoardHoles n F) (cornerZone (!s) (!t))).card≠3 :=
  unique_from_normal large (fun pk tot low first=>
    ⟨even_four_adjacent large fourth pk tot low first,even_four_opposite large fourth pk tot low first⟩)
    pack total each s t triple

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.unique_triple_four
