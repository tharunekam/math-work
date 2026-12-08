import ShallowTables
import ColumnChoices

namespace PentominoShallow

def physicalStep (p k : Nat) : Bool :=
  (table p k).all fun state =>
    (successors (holesAt p k) state).all fun out => decide (out ∈ table p (k+1))

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000

theorem physical0 : (List.range 21).all (physicalStep 0) = true := by decide +kernel
theorem physical1 : (List.range 21).all (physicalStep 1) = true := by decide +kernel
theorem physical2 : (List.range 21).all (physicalStep 2) = true := by decide +kernel
theorem physical3 : (List.range 21).all (physicalStep 3) = true := by decide +kernel

theorem step_sound {p k state : Nat} {t : Tile} (hp : p<4) (hk : k<21)
    (prior : state ∈ table p k) (physical : Realizes tiles t)
    (holes_free : state/128 &&& holesAt p k = 0)
    (disjoint : free (state/128 ||| holesAt p k) (state%128) 0 t = true)
    (covered : ((state/128 ||| holesAt p k) ||| t.1) &&& 31 = 31) :
    ((state%128 ||| t.2.1)*128+t.2.2) ∈ table p (k+1) := by
  have allSteps : (List.range 21).all (physicalStep p) = true := by
    have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact physical0
    · exact physical1
    · exact physical2
    · exact physical3
  have perWidth := List.all_eq_true.mp allSteps k (List.mem_range.mpr hk)
  have perState := List.all_eq_true.mp perWidth state prior
  have member := successor_contains physical holes_free disjoint covered
  exact of_decide_eq_true (List.all_eq_true.mp perState _ member)

end PentominoShallow

#print axioms PentominoShallow.step_sound
