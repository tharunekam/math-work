import ComputeMemo
import GraphMemoData

/-! The complete original finite equation under the pinned ordinary kernel. -/
namespace W402.ConcreteMemo

open W402.GrowthProgram W402.MemoProof

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def initialBoard : Board := ⟨2, 0⟩

noncomputable def fullProgram : Program Board (Nat → Nat) :=
  program W402.MemoData.retain W402.MemoData.pivotWord W402.MemoData.referenceWord

theorem full_checked :
    fullProgram.check 20 initialBoard 169648 186528929344327119 = true := by
  decide +kernel

end W402.ConcreteMemo

#print axioms W402.ConcreteMemo.full_checked
