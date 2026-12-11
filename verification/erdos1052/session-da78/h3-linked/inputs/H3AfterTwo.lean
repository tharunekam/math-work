import WitegUnion65Bridge324f
import Packed11621
import Packed14449

/-! Extend the previously checked 65-cell interface by two literal packed positives. -/
namespace H3AfterTwo
open WitegNumericInstructions WitegNumericRemainder324f WitegRejectedCover WitegUnion65Bridge324f

def newOrdinary : Nat × Nat := (11621, 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28)
def newSix : Nat × Nat := (14449, 0x1e03efabb5b747afeefeaba3bfff563abaeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b3d)
def leftOrdinary := (remaining selected65).filter (fun p => !([newOrdinary].contains p))
def leftSix := (sixHoleRows.zip sixHolesCells).filter (fun p => !([newSix].contains p))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem counts : leftOrdinary.length = 783 ∧ leftSix.length = 72 := by
  decide +kernel

theorem stepOrdinary :
    (remaining selected65).all (accepts .ordinary) = true ↔
      leftOrdinary.all (accepts .ordinary) = true := by
  apply remove_checked .ordinary (remaining selected65) [newOrdinary]
  change (test .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 && true) = true
  rw [H3Check11621.accepted]
  rfl

theorem stepSix :
    verify .sixHoles sixHoleRows sixHolesCells = true ↔
      leftSix.all (accepts .sixHoles) = true := by
  rw [verify_zip .sixHoles sixHoleRows sixHolesCells (by decide +kernel)]
  apply remove_checked .sixHoles (sixHoleRows.zip sixHolesCells) [newSix]
  change (test .sixHoles 14449 0x1e03efabb5b747afeefeaba3bfff563abaeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b3d && true) = true
  rw [H3Check14449.accepted]
  rfl

theorem finishWith65
    (old : verify .ordinary ordinaryRows ordinaryCells = true ↔
      (remaining selected65).all (accepts .ordinary) = true)
    (ordinary : leftOrdinary.all (accepts .ordinary) = true)
    (six : leftSix.all (accepts .sixHoles) = true) : RowsClosed :=
  finish (old.mpr (stepOrdinary.mpr ordinary)) (stepSix.mpr six)

#print axioms counts
#print axioms stepOrdinary
#print axioms stepSix
#print axioms finishWith65
end H3AfterTwo
