import W51StripAutomaton
import Ruliology.CellularAutomata.Rule30LongRunTails

/-! Comparison with the sponsor's published width-five tail language in
Rule30LongRunTails (PRs 437 and 456). The product certificate identifies
316 jointly productive pairs. It gives an inclusion and an explicit
strict witness for the observer after nine black center bits. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.SponsorStripComparison

open W51.StripAutomaton
open Ruliology.CellularAutomata.Rule30LongRunTails

private def pairMasks : Array Nat := #[
  0x808000000000000001,
  0x800200410000200020008012,
  0x20008021000000204000400104,
  0x10042000040008000800008,
  0x200000400000040400000010021,
  0x10000884009448508040870069,
  0x1001100010000800080000080,
  0x2000020000008080000001000202,
  0x10080000000000401,
  0x10004208049a080181045080a42,
  0x400000800008180a0800083201481,
  0x40400102020525482850a114,
  0x80002100002808100000310044001,
  0x10000000000800100400100020008,
  0x2000100000000040001,
  0x100020004e9101b00805040a14c8,
  0x100044000100808000002002200001,
  0x100000000000002000001,
  0x800800110200c110020407245081,
  0x200400000000808000100210000001,
  0x200000001,
  0x20000100100a04002020712204001,
  0x400000040000410000001000000202,
  0x808020002000000001,
  0x4000010208802022210200001,
  0x46000000080000020008,
  0x808000100000000001,
  0x10840802102010000001,
  0x1100000010000001001080,
  0x808020000000000001,
  0x48820102000000001,
  0x100000004000000300004000,
  0x840020100000000001,
  0x4000000200000002000200000,
  0x10000000100010000000]

private def related (q : Nat) (s : State) : Bool := (pairMasks[q]?.getD 0).testBit s.val

private theorem live_relation : ∀ (q : Fin 35) (s : State), related q.val s=true → s≠dead := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem forwards : ∀ (q : Fin 35) (s : State) (a : Bool), related q.val s=true →
    match tail5MinDfaStep q.val a with
    | none => True
    | some j => j<35 ∧ jump s a≠dead ∧ related j (jump s a)=true := by
  have checked : ∀ (q : Fin 35) (s : State) (a : Bool), related q.val s=true →
      (match tail5MinDfaStep q.val a with
      | none => true
      | some j => decide (j<35 ∧ jump s a≠dead ∧ related j (jump s a)=true))=true := by
    decide +kernel
  intro q s a link
  have verified := checked q s a link
  cases step : tail5MinDfaStep q.val a with
  | none => trivial
  | some j =>
    have result : decide (j<35 ∧ jump s a≠dead ∧ related j (jump s a)=true)=true := by
      simpa only [step] using verified
    exact of_decide_eq_true result

private theorem simulate (v : List Bool) (q : Fin 35) (s : State) (link : related q.val s=true)
    (ok : tail5MinDfaAccepts q.val v=true) : accepts s v=true := by
  induction v generalizing q s with
  | nil => exact decide_eq_true (live_relation q s link)
  | cons a v ih =>
    have step := forwards q s a link
    cases eq : tail5MinDfaStep q.val a with
    | none => simp [tail5MinDfaAccepts,tail5MinDfaRun,eq] at ok
    | some j =>
      rw [eq] at step
      obtain ⟨bound,live,link'⟩ := step
      have rest : tail5MinDfaAccepts j v=true := by
        simpa only [tail5MinDfaAccepts,tail5MinDfaRun,eq] using ok
      have accepted := ih (⟨j,bound⟩ : Fin 35) (jump s a) link' rest
      simp [accepts,live,accepted]

theorem five_implies_six (v : List Bool) (h : tailOK 5 (longSet 5 9) v=true) :
    accepts 0 v=true := simulate v 0 0 (by decide +kernel) ((tailOK5_iff_minDfa35 v).mp h)

def witness : List Bool := [false,false,false,false,false,false,false,false,false,false,true,false,false]

theorem strict_witness : accepts 0 witness=true ∧ tailOK 5 (longSet 5 9) witness=false := by
  constructor
  · decide +kernel
  · cases e : tailOK 5 (longSet 5 9) witness with
    | false => rfl
    | true =>
      have accepted := (tailOK5_iff_minDfa35 witness).mp e
      have rejects : tail5MinDfaAccepts 0 witness=false := by decide +kernel
      rw [rejects] at accepted
      contradiction

#print axioms five_implies_six
#print axioms strict_witness
end W51.SponsorStripComparison
