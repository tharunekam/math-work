import ThirteenFullRigidity
import ExtensionCensusCore
import ThirteenExceptionalPencils

namespace Erdos132.RigidRareRanks
open Erdos132.ExtensionCensus (occurrences)

set_option maxHeartbeats 70000000
set_option maxRecDepth 100000

def records : List (ℕ × List ℕ) :=
  (Erdos132.ThirteenExceptionalPencils.word124,[3,1,4,7,9,12,13]) :: Erdos132.ThirteenFullRigidity.profiles

def largerLabels (r : ℕ × List ℕ) (i : ℕ) : List ℕ :=
  (List.range r.2.length).filter fun j => decide (r.2.getD i 0 < r.2.getD j 0 ∧ 0<occurrences j 78 r.1)

private def certified (r : ℕ × List ℕ) : Bool :=
  (List.range r.2.length).all fun i => decide (occurrences i 78 r.1 ≤ 13 ∨ 3 ≤ (largerLabels r i).length)

private theorem table : records.all certified=true := by decide

theorem above_heavy {r : ℕ × List ℕ} (mem : r∈records) {i : ℕ} (bound : i<r.2.length)
    (heavy : 13<occurrences i 78 r.1) : 3≤(largerLabels r i).length := by
  have row := List.all_eq_true.mp table r mem
  have good : occurrences i 78 r.1 ≤ 13 ∨ 3 ≤ (largerLabels r i).length :=
    of_decide_eq_true (List.all_eq_true.mp row i (List.mem_range.mpr bound))
  exact good.resolve_left (Nat.not_le_of_gt heavy)

end Erdos132.RigidRareRanks
#print axioms Erdos132.RigidRareRanks.above_heavy
