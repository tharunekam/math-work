import lemmas.E1052SessionB3e8.Row706.Cursors

/-! A source-size experiment with all 27 original row706 checks.
Session sess-20261214-0606-b3e8. Original row and residual-interface credits
are preserved in the unchanged imported sources. No transition is omitted. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052H3B3e8.BlockExperiment
open E1052SessionB3e8.Row706 H3ResidualF2f3 H3SegmentedF2f3

def cursors : List Cursor := [cursor00, cursor01, cursor02, cursor03, cursor04, cursor05, cursor06, cursor07, cursor08, cursor09, cursor10, cursor11, cursor12, cursor13, cursor14, cursor15, cursor16, cursor17, cursor18, cursor19, cursor20, cursor21, cursor22, cursor23, cursor24, cursor25, cursor26, cursor27]
def fuels : List Nat := [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]
def test (i : Nat) : Bool :=
  checkSegment WitegSingleExceptions.filter 15569 53 .ordinary
    70368744177664 (fuels.getD i 0)
    (cursors.getD i ([], 0)) (cursors.getD (i+1) ([], 0))
def Claims (first : Nat) : Nat → Prop
  | 0 => True
  | count+1 => test first = true ∧ Claims (first+1) count

theorem all_original_checks : Claims 0 27 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms all_original_checks
end E1052H3B3e8.BlockExperiment
