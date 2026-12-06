import ThirteenFullRigidity
import ExtensionCensusCore
import ThirteenExceptionalPencils

namespace Erdos132.RigidRareRanks
open Erdos132.ExtensionCensus (occurrences)
open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.ThirteenWordOrbit (representative)

set_option maxHeartbeats 70000000
set_option maxRecDepth 100000

def records : List (ℕ × List ℕ) :=
  (Erdos132.ThirteenExceptionalPencils.word124,[3,1,4,7,9,12,13]) ::
  (representative 151,[3,2,1,1,1,4]) :: (representative 213,[1,1,1,1,1,1,1]) ::
  (representative 214,[1,1,1,1,1,1]) :: Erdos132.ThirteenFullRigidity.profiles

def largerLabels (r : ℕ × List ℕ) (i : ℕ) : List ℕ :=
  (List.range r.2.length).filter fun j => decide (r.2.getD i 0 < r.2.getD j 0 ∧ 0<occurrences j 78 r.1)

private def certified (r : ℕ × List ℕ) : Bool :=
  (List.range r.2.length).all fun i => decide (occurrences i 78 r.1 ≤ 13 ∨ 3 ≤ (largerLabels r i).length)

private theorem table : records.all certified=true := by decide +kernel

private def rangeOK (r : ℕ × List ℕ) : Bool :=
  decide (r.2.length ≤ 8 ∧ ∀ i j : Vertex, i < j → colour r.1 i j < r.2.length)

private theorem range_table : records.all rangeOK = true := by decide +kernel

theorem width {r : ℕ × List ℕ} (mem : r∈records) : r.2.length ≤ 8 :=
  (of_decide_eq_true (List.all_eq_true.mp range_table r mem) :
    r.2.length ≤ 8 ∧ ∀ i j : Vertex, i < j → colour r.1 i j < r.2.length).1

theorem bounded {r : ℕ × List ℕ} (mem : r∈records) {i j : Vertex} (ij : i < j) :
    colour r.1 i j < r.2.length :=
  (of_decide_eq_true (List.all_eq_true.mp range_table r mem) :
    r.2.length ≤ 8 ∧ ∀ i j : Vertex, i < j → colour r.1 i j < r.2.length).2 i j ij

theorem above_heavy {r : ℕ × List ℕ} (mem : r∈records) {i : ℕ} (bound : i<r.2.length)
    (heavy : 13<occurrences i 78 r.1) : 3≤(largerLabels r i).length := by
  have row := List.all_eq_true.mp table r mem
  have good : occurrences i 78 r.1 ≤ 13 ∨ 3 ≤ (largerLabels r i).length :=
    of_decide_eq_true (List.all_eq_true.mp row i (List.mem_range.mpr bound))
  exact good.resolve_left (Nat.not_le_of_gt heavy)

end Erdos132.RigidRareRanks
#print axioms Erdos132.RigidRareRanks.width
#print axioms Erdos132.RigidRareRanks.bounded
#print axioms Erdos132.RigidRareRanks.above_heavy
