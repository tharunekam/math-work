module
prelude
public import ListTripleBridge
public import DescendingRowAudit

@[expose] public section
namespace Erdos41.OldGapThresholds

/-- The ordered-anchor padding estimate, multiplied by three to remove all
division. Strictly more than half the quotient gaps forces at most four
anchor points per residue window at every height from 84. -/
theorem four_anchors {H L T : Nat} (large : 84≤H) (heavy : H<2*L)
    (coarse : T≤8)
    (ordered : 3*T*L≤6*H+3*T*(T-1)+T*(T-1)*(T-2)) : T≤4 := by
  by_cases done : T≤4
  · exact done
  · have cases' : T=5 ∨ T=6 ∨ T=7 ∨ T=8 := by omega
    rcases cases' with rfl | rfl | rfl | rfl <;> omega

/-- The version needed at equality, where the coarse anchor bound is nine. -/
theorem four_anchors_equal {H L T : Nat} (large : 97≤H) (heavy : H≤2*L)
    (coarse : T≤9)
    (ordered : 3*T*L≤6*H+3*T*(T-1)+T*(T-1)*(T-2)) : T≤4 := by
  by_cases done : T≤4
  · exact done
  · have cases' : T=5 ∨ T=6 ∨ T=7 ∨ T=8 ∨ T=9 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The final matching constraint confines lower-half changes to at most
three offsets beyond twice the deficit, including its parity refinement. -/
theorem offset_cap {s k parity : Nat} (degree : s/2+parity≤k+1) :
    s+2*parity≤2*k+3 := by omega

def oldPrefix (row : List Nat) (H : Nat) : List Nat :=
  ((List.range H).map (fun x => x+1)).filter (fun d => row.any (fun a => row.contains (a+d)))

/-- Exact witnesses for the two exceptional heights of the old-gap bound. -/
theorem witness_four :
    ListTripleBridge.Unique (fun x => x∈([0,1,4] : List Nat)) ∧
    oldPrefix [0,1,4] 4=[1,3,4] := by
  exact ⟨DescendingRowAudit.increasing_row _ (by decide +kernel),by decide⟩

theorem witness_eight :
    ListTripleBridge.Unique (fun x => x∈([0,6,8,13] : List Nat)) ∧
    oldPrefix [0,6,8,13] 8=[2,5,6,7,8] := by
  exact ⟨DescendingRowAudit.increasing_row _ (by decide +kernel),by decide⟩

end Erdos41.OldGapThresholds
#print axioms Erdos41.OldGapThresholds.four_anchors
#print axioms Erdos41.OldGapThresholds.four_anchors_equal
#print axioms Erdos41.OldGapThresholds.offset_cap
#print axioms Erdos41.OldGapThresholds.witness_four
#print axioms Erdos41.OldGapThresholds.witness_eight
