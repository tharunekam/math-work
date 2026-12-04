import Green14Endpoint
import RankPicker

namespace Green14Search

/-- A failed check returns zero. The expected positive count requires all
831407 chronological rank bits to be accounted for. -/
def finalPosition : Nat :=
  match visit Green14Rank.pick 218 48 Green14Rank.initial initialRed initialBlue with
  | none => 0
  | some after => after.position

/-- Run separately from the semantic modules so compute use can be measured. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedPosition : finalPosition = 831407 := by decide +kernel

theorem canonicalChild : ExactH1 := by
  apply fromClosedSearch Green14Rank.pick 218 48 Green14Rank.initial
  intro failed
  have impossible : (0 : Nat) = 831407 := by
    simpa only [finalPosition, failed] using checkedPosition
  exact (by decide : (0 : Nat) ≠ 831407) impossible

end Green14Search
