import AssemblePieces
import Packed11621
import Packed14449

/-! Reduce both actual full Boolean equalities to the remaining contiguous intervals. -/
namespace H3TwoCells
open WitegForest WitegNumericInstructions WitegRejectedCover WitegNumericAssembly

private theorem headSplit {xs : List Nat} {x : Nat}
    (h : xs.head? = some x) : xs = x :: xs.tail := by
  cases xs with
  | nil => simp at h
  | cons y ys =>
    change some y = some x at h
    cases Option.some.inj h
    rfl

theorem insertAt {m : Mode} (rs cs : List Nat) (i : Nat)
    {w c : Nat}
    (hw : (rs.drop i).head? = some w)
    (hc : (cs.drop i).head? = some c)
    (pre : verify m (rs.take i) (cs.take i) = true)
    (hit : test m w c = true)
    (post : verify m (rs.drop i).tail (cs.drop i).tail = true) :
    verify m rs cs = true := by
  have p := verifyInsert pre hit post
  rw [← headSplit hw, ← headSplit hc,
      List.take_append_drop, List.take_append_drop] at p
  exact p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem reduce
    (a : verify .ordinary (ordinaryRows.take 311) (ordinaryCells.take 311) = true)
    (b : verify .ordinary (ordinaryRows.drop 311).tail (ordinaryCells.drop 311).tail = true)
    (c : verify .sixHoles (sixHoleRows.take 43) (sixHolesCells.take 43) = true)
    (d : verify .sixHoles (sixHoleRows.drop 43).tail (sixHolesCells.drop 43).tail = true) :
    RowsClosed := by
  apply finish
  · exact insertAt ordinaryRows ordinaryCells 311 (w := 11621)
      (c := 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28)
      (by decide +kernel) (by decide +kernel) a H3Check11621.accepted b
  · exact insertAt sixHoleRows sixHolesCells 43 (w := 14449)
      (c := 0x1e03efabb5b747afeefeaba3bfff563abaeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b3d)
      (by decide +kernel) (by decide +kernel) c H3Check14449.accepted d

#print axioms H3TwoCells.insertAt
#print axioms H3TwoCells.reduce
end H3TwoCells
