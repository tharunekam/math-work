import UniqueTripleFour
import ZeroTwoTriples
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical

theorem unique_triple_zero {n : Nat} (sides : n=60 ∨ (90≤n ∧ n%6=0))
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t) (s t : Bool)
    (triple : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=3) :
    (zoneHoles n (BoardHoles n F) (cornerZone s (!t))).card≠3 ∧
    (zoneHoles n (BoardHoles n F) (cornerZone (!s) t)).card≠3 ∧
    (zoneHoles n (BoardHoles n F) (cornerZone (!s) (!t))).card≠3 := by
  have large : 30≤n := by rcases sides with rfl|⟨h,_⟩ <;> omega
  exact unique_from_normal large (fun pk tot low first=>
    ⟨zero_adjacent sides pk tot low first,zero_opposite sides pk tot low first⟩) pack total each s t triple

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.unique_triple_zero
