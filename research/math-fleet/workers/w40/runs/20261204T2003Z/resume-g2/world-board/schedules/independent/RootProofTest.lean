import BoundaryInitial
import BoundaryFinal
import RowAudit
namespace W40BoundPairs
set_option maxRecDepth 131072
set_option maxHeartbeats 10000000
open W40PackedBoard W40SharedWorlds W40Joint W40Coloring W40Reflection W40PairData W40FullPairs
def Passed := ∀ (i : Nat), i < 1899 → ∀ {h : Coloring}, Holds h (cube (left (record i))) →
  Holds (mirror h) (cube (right (record i))) → Target h

theorem pair_target {i : Nat} (lower : i<1899) (passed : Passed) {h : Coloring}
    (a : Holds h (cube (left (record i)))) (b : Holds (mirror h) (cube (right (record i)))) : Target h :=
  passed i lower a b

private theorem maskBit {width bit : Nat} (inside : bit < width) :
    ((1 <<< width)-1 : Nat).testBit bit = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using inside

theorem solved (t : ∀ {v : Nat → Bool} {r : Nat}, (∀ j, modelsClause v (W40Joint.read j)) → Good v r WaveBoundary0.board → Good v r WaveBoundary22.board) : Passed := by
  intro i lo h a b pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  let v := fun n => W40Rules.atomValue h (W40GuardedRows.decode n)
  have rules : ∀ j, modelsClause v (read j) := tableModels audited pk no (W40Rules.fixedUnits_hold c1 c2 c3 c4)
  have mem : regionAt i ∈ members := List.mem_map.mpr ⟨i,List.mem_range.mpr lo,rfl⟩
  have assignment : holds v (regionAt i) := W40SharedGeometry.compatible _ a b
  obtain ⟨world,_,inside,fit⟩ := select_world members mem assignment 0
  have initial := W40BoundarySource.good v world fit
  have next21 := t rules initial
  have clear := conflicts_clear next21 1040
  rw [W40BoundarySink.conflicts.down] at clear
  have bound : world < 17329 := by simpa only [Nat.zero_add,W40TrieGlobalInitial.width] using inside
  have bit := maskBit bound
  simp only [bit] at clear
  exact Bool.noConfusion clear
end W40BoundPairs
#print axioms W40BoundPairs.solved
