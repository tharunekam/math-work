import OrientedMemo
import GraphMemoData

/-! The complete graph certificate under interchangeable marked vertices at its measured height. -/
namespace W402.ConcreteMemo

open W402.GrowthProgram W402.MemoProof
open SimpleGraph

def initialBoard : Board := ⟨2, 0⟩

noncomputable def fullProgram : Program Board (Nat → Nat) :=
  W402.OrientedMemo.orientedProgram W402.MemoData.retain W402.MemoData.includeLong W402.MemoData.pivotWord W402.MemoData.referenceWord

theorem initial_stable : Stable initialBoard := by
  refine ⟨by decide, ?_⟩
  intro first second _ _ edge
  simp [initialBoard, adjacent] at edge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_checked :
    fullProgram.check 19 initialBoard 115300 126772663926696547 = true := by
  decide +kernel

theorem bounded_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b initialBoard) :=
  W402.OrientedMemo.check_impossible world apart W402.MemoData.retain W402.MemoData.includeLong W402.MemoData.pivotWord
    W402.MemoData.referenceWord 19 initialBoard 115300 126772663926696547
    initial_stable full_checked

end W402.ConcreteMemo

#print axioms W402.ConcreteMemo.initial_stable
#print axioms W402.ConcreteMemo.full_checked
#print axioms W402.ConcreteMemo.bounded_unrealizable
