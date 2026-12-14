import BlockChecksB3e8

/-! Composition of all exact original row706 segment checks.
Session sess-20261214-0606-b3e8. The inherited finite-search mathematics,
certificate and residual-adapter credits remain in the imported sources.
The original accepted and closed statements are retained literally. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052H3B3e8.BlockExperiment
open E1052SessionB3e8.Row706 H3ResidualF2f3 H3SegmentedF2f3
open WitegForest WitegNumericInstructions WitegRejectedCover

theorem claims_preserve_residual (first count : Nat) (h : Claims first count) :
    rowResidual (cursors.getD first ([], 0)) =
      rowResidual (cursors.getD (first + count) ([], 0)) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have step := checkSegment_preserves_residual WitegSingleExceptions.filter
      15569 53 .ordinary 70368744177664 (fuels.getD first 0)
      (cursors.getD first ([], 0)) (cursors.getD (first + 1) ([], 0)) h.1
    exact step.trans (by
      simpa only [rowResidual, Nat.add_assoc, Nat.add_comm 1 count] using ih (first + 1) h.2)

theorem residual_closed : rowResidual cursor00 = some 0 :=
  claims_preserve_residual 0 27 all_original_checks

theorem position : ordinaryRows[474]? = some 15569 ∧
    ordinaryCells[474]? = some 0x1f6fa83ed07ad83d6de8dd076809b0136eeef56f7fefffab68ed77df757f7ff7f7ff7f7ff7ffabfeafffbffefed6d6ddb0741dbbab5fd5d7b6000ebd7bdff7fdff576ebaeed7d5d01f5d6bfffeffffbfffed5d7affabb407dadd0074746e3fd7d5b7bfefbfeafbeac6dec75eed75d76b7abfbfdb7df7aeef06dd7b5d7af5c75ebd6fb7def7dfead137d75fb6fab5b2e := by decide +kernel

theorem accepted : WitegNumericInstructions.test .ordinary 15569 0x1f6fa83ed07ad83d6de8dd076809b0136eeef56f7fefffab68ed77df757f7ff7f7ff7f7ff7ffabfeafffbffefed6d6ddb0741dbbab5fd5d7b6000ebd7bdff7fdff576ebaeed7d5d01f5d6bfffeffffbfffed5d7affabb407dadd0074746e3fd7d5b7bfefbfeafbeac6dec75eed75d76b7abfbfdb7df7aeef06dd7b5d7af5c75ebd6fb7def7dfead137d75fb6fab5b2e = true := by
  apply test_of_residual .ordinary 15569 0x1f6fa83ed07ad83d6de8dd076809b0136eeef56f7fefffab68ed77df757f7ff7f7ff7f7ff7ffabfeafffbffefed6d6ddb0741dbbab5fd5d7b6000ebd7bdff7fdff576ebaeed7d5d01f5d6bfffeffffbfffed5d7affabb407dadd0074746e3fd7d5b7bfefbfeafbeac6dec75eed75d76b7abfbfdb7df7aeef06dd7b5d7af5c75ebd6fb7def7dfead137d75fb6fab5b2e
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [cutoff_exact]
    have h := residual_closed
    rw [initial] at h
    exact h

theorem closed : (searchMode 15569 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted


#print axioms claims_preserve_residual
#print axioms residual_closed
#print axioms position
#print axioms accepted
#print axioms closed
end E1052H3B3e8.BlockExperiment
