import ConcreteMemo
import GraphMemoData

/-! The complete original graph certificate at its measured visit depth. -/
namespace W402.ConcreteMemo

open W402.GrowthProgram W402.MemoProof
open SimpleGraph

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def initialBoard : Board := ⟨2, 0⟩

noncomputable def fullProgram : Program Board (Nat → Nat) :=
  program W402.MemoData.retain W402.MemoData.pivotWord W402.MemoData.referenceWord

theorem initial_stable : Stable initialBoard := by
  refine ⟨by decide, ?_⟩
  intro first second _ _ edge
  simp [initialBoard, adjacent] at edge

theorem full_checked :
    fullProgram.check 20 initialBoard 169648 186528929344327119 = true := by
  decide +kernel

theorem bounded_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b initialBoard) :=
  check_impossible world apart W402.MemoData.retain W402.MemoData.pivotWord
    W402.MemoData.referenceWord 20 initialBoard 169648 186528929344327119
    initial_stable full_checked

end W402.ConcreteMemo

#print axioms W402.ConcreteMemo.initial_stable
#print axioms W402.ConcreteMemo.full_checked
#print axioms W402.ConcreteMemo.bounded_unrealizable
