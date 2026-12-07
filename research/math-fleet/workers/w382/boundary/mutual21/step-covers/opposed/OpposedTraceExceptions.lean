import OpposedTraceShape

namespace Erdos142Interval90.OpposedDifferences

set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Complete native list of boards escaping all seventeen shared differences. -/
def exceptionalTrace : List (Nat × List (Nat × Nat)) := [
  (998133963127514579048713501,[(2,29),(21,15),(33,6),(40,3),(43,1)]),
  (1037793917615096622908096925,[(25,15),(37,6)]),
  (1037793917615096622908096973,[(25,15),(37,6)]),
  (1037793917615096622908096985,[(25,15),(37,6)])]

private theorem exactTrace : exceptionalTrace.all (fun r =>
    decide (progressions r.1 = r.2)) = true := by decide +kernel

private theorem physicalTrace : exceptionalTrace.all (fun r =>
    checked ⟨r.1,r.2.map Prod.snd⟩) = true := by decide +kernel

private theorem avoidsTrace : exceptionalTrace.all (fun r =>
    r.2.all (fun p => !sharedSteps.contains p.2)) = true := by decide +kernel

private theorem bothExtra : exceptionalTrace.all (fun r =>
    ((r.2.any (fun p => p.2 == 6)) && (r.2.any (fun p => p.2 == 15)))) = true := by
  decide +kernel

theorem exceptional_facts {w : Nat} {ps : List (Nat × Nat)} (mem : (w,ps) ∈ exceptionalTrace) :
    Opposed w ∧ progressions w = ps ∧ (∀ a d, Window w a d → d ∉ sharedSteps) ∧
    (∃ a, Window w a 6) ∧ (∃ a, Window w a 15) := by
  have physical := facts (List.all_eq_true.mp physicalTrace (w,ps) mem)
  have eq : progressions w = ps := of_decide_eq_true (List.all_eq_true.mp exactTrace (w,ps) mem)
  have absent := List.all_eq_true.mp avoidsTrace (w,ps) mem
  have choices := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bothExtra (w,ps) mem)
  refine ⟨physical.1,eq,?_,?_,?_⟩
  · intro a d on
    have member : (a,d) ∈ ps := eq ▸ mem_progressions.mpr on
    simpa using List.all_eq_true.mp absent (a,d) member
  · obtain ⟨⟨a,d⟩,on,hd⟩ := List.any_eq_true.mp choices.1
    have dd : d = 6 := by simpa using hd
    subst d
    exact ⟨a,mem_progressions.mp (eq.symm ▸ on)⟩
  · obtain ⟨⟨a,d⟩,on,hd⟩ := List.any_eq_true.mp choices.2
    have dd : d = 15 := by simpa using hd
    subst d
    exact ⟨a,mem_progressions.mp (eq.symm ▸ on)⟩

#print axioms exceptional_facts

end Erdos142Interval90.OpposedDifferences
