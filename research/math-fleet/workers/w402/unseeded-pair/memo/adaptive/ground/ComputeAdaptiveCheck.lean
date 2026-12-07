import ComputeAdaptive
import GraphMemoData

/-! The full two-mark 115300-node equation with selective path lengths. -/
namespace W402.ConcreteMemo
open W402.GrowthProgram W402.MemoProof
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def initialBoard : Board := ⟨2, 0⟩

noncomputable def fullProgram : Program Board (Nat → Nat) :=
  W402.OrientedMemo.orientedProgram W402.MemoData.retain W402.MemoData.includeLong W402.MemoData.pivotWord W402.MemoData.referenceWord

theorem full_checked :
    fullProgram.check 19 initialBoard 115300 126772663926696547 = true := by
  decide +kernel

end W402.ConcreteMemo

#print axioms W402.ConcreteMemo.full_checked
