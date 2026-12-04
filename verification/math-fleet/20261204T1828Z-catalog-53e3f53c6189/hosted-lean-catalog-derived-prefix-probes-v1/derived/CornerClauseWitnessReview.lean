import CornerFastIncidenceReview

/-!
Candidate witness derivation from an actual numeric clause.
The derivation selects a candidate only. fastCheck remains the acceptance gate,
including every bound, full-footprint validity check and signed inclusion check.
No external witness table is used.
-/

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerClauseWitnessReview

def witnessWord (saved : CNF.Clause Nat) : Nat :=
  match saved with
  | [(u, false), (v, false)] =>
      if 0 < u ∧ u ≤ 1152 then
        if 0 < v ∧ v ≤ 1152 then
          1 + 4 * (u - 1) + 8192 * (v - 1)
        else if 1153 ≤ v ∧ v ≤ 1441 then
          2 + 4 * (u - 1) + 8192 * (v - 1153)
        else 3
      else 3
  | _ =>
      match saved.getLast? with
      | some (h, true) =>
          if 1153 ≤ h ∧ h ≤ 1441 then 4 * (h - 1153) else 3
      | _ => 3

def clauseCheck (saved : CNF.Clause Nat) : Bool :=
  CornerFastIncidenceReview.fastCheck (witnessWord saved) saved

theorem clauseCheck_sound {F : Family} (packing : IsPacking 35 F)
    (saved : CNF.Clause Nat) (accepted : clauseCheck saved = true)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v) :
    saved.eval b = true := by
  exact CornerFastIncidenceReview.fastCheck_sound packing (witnessWord saved)
    saved accepted b same

#print axioms clauseCheck_sound
end Packing35.CornerClauseWitnessReview
