import lemmas.E1052SessionA4gm.PackedAdvance

/-!
# Independent literal contracts for exact packed H3 evaluation

The original residual evaluator and the original packed test occur directly in
these types. No result type is inferred from a declaration under review.
In particular, the first contract compares complete `Option` results for every
input; it has no success, positivity, validity or nonzero-code premise.

Independent review: sess-20261214-0603-a4gm / swarm_audit.
-/

namespace E1052SessionA4gm.ExpectedTypes

open WitegForest

/-- Every pending state and search depth is retained, including error results. -/
theorem packed_advance_commutes
    (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel : Nat) (pending : List (Nat × Option State)) (word : Nat) :
    (E1052SessionA4gm.packedAdvance P price c fuel pending word).map
        (fun cursor : List (Nat × Option State) × Nat =>
          (cursor.1, WitegNumericInstructions.expand cursor.2)) =
      H3ResidualF2f3.advance P price c fuel pending
        (WitegNumericInstructions.expand word) := by
  exact E1052SessionA4gm.packedAdvance_exact P price c fuel pending word

/-- Exhausting work yields the original decoder's exact suffix, not a Boolean surrogate. -/
theorem packed_decoder_completion
    (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel depth : Nat) (state : State) (word finalWord : Nat)
    (completed : E1052SessionA4gm.packedAdvance P price c fuel
      [(depth, some state)] word = some ([], finalWord)) :
    WitegPricesRun.decode P price c depth state
        (WitegNumericInstructions.expand word) =
      some (WitegNumericInstructions.expand finalWord) :=
  E1052SessionA4gm.packed_decode_of_advance
    P price c fuel depth state word finalWord completed

/-- The original forcing and price-cache wrappers preserve the same complete result. -/
theorem cached_packed_advance_commutes
    (P : Nat → Nat → Bool) (w exponent : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List (Nat × Option State)) (word : Nat) :
    (E1052SessionA4gm.cachedPackedAdvance P w exponent mode cut fuel pending word).map
        (fun cursor : List (Nat × Option State) × Nat =>
          (cursor.1, WitegNumericInstructions.expand cursor.2)) =
      H3SegmentedF2f3.cachedAdvance P w exponent mode cut fuel pending
        (WitegNumericInstructions.expand word) :=
  E1052SessionA4gm.cachedPackedAdvance_exact
    P w exponent mode cut fuel pending word

/-- Acceptance checks every field of the endpoint and reconstructs the original advance. -/
theorem checked_segment_sound
    (P : Nat → Nat → Bool) (w exponent : Nat) (mode : Mode) (cut fuel : Nat)
    (start finish : List (Nat × Option State) × Nat)
    (checked : E1052SessionA4gm.checkPackedSegment
      P w exponent mode cut fuel start finish = true) :
    H3ResidualF2f3.advance P
        (WitegRawTerminals.valueAt (makeConfig w exponent mode).tailCap
          (WitegDyadicFast.fastTable w exponent cut))
        (makeConfig w exponent mode) fuel start.1
        (WitegNumericInstructions.expand start.2) =
      some (finish.1, WitegNumericInstructions.expand finish.2) :=
  E1052SessionA4gm.checkPackedSegment_sound
    P w exponent mode cut fuel start finish checked

/-- Segment soundness transports the unchanged original residual on both sides. -/
theorem checked_segment_residual
    (P : Nat → Nat → Bool) (w exponent : Nat) (mode : Mode) (cut fuel : Nat)
    (start finish : List (Nat × Option State) × Nat)
    (checked : E1052SessionA4gm.checkPackedSegment
      P w exponent mode cut fuel start finish = true) :
    H3ResidualF2f3.residual P
        (WitegRawTerminals.valueAt (makeConfig w exponent mode).tailCap
          (WitegDyadicFast.fastTable w exponent cut))
        (makeConfig w exponent mode) start.1
        (WitegNumericInstructions.expand start.2) =
      H3ResidualF2f3.residual P
        (WitegRawTerminals.valueAt (makeConfig w exponent mode).tailCap
          (WitegDyadicFast.fastTable w exponent cut))
        (makeConfig w exponent mode) finish.1
        (WitegNumericInstructions.expand finish.2) :=
  E1052SessionA4gm.checkPackedSegment_preserves_residual
    P w exponent mode cut fuel start finish checked

/-- Composing two checked cursors adds no positivity or successful-search hypothesis. -/
theorem two_segments_compose
    (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (firstFuel secondFuel : Nat)
    (start middle finish : List (Nat × Option State) × Nat)
    (first : E1052SessionA4gm.packedAdvance
      P price c firstFuel start.1 start.2 = some middle)
    (second : E1052SessionA4gm.packedAdvance
      P price c secondFuel middle.1 middle.2 = some finish) :
    H3ResidualF2f3.residual P price c start.1
        (WitegNumericInstructions.expand start.2) =
      H3ResidualF2f3.residual P price c finish.1
        (WitegNumericInstructions.expand finish.2) :=
  E1052SessionA4gm.compose_packed_segments
    P price c firstFuel secondFuel start middle finish first second

/-- Only the four original configuration guards and exact completed cursor are required. -/
theorem literal_original_test
    (mode : Mode) (w cell fuel : Nat)
    (valid : (makeConfig w 53 mode).valid = true)
    (positive : 0 < w)
    (cutoff : 4 < 2 ^ (cell % 128))
    (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (completed : E1052SessionA4gm.packedAdvance WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode) fuel
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (cell >>> 7) = some ([], 0)) :
    WitegNumericInstructions.test mode w cell = true :=
  E1052SessionA4gm.packed_test_of_advance
    mode w cell fuel valid positive cutoff denominator completed

#print axioms packed_advance_commutes
#print axioms packed_decoder_completion
#print axioms cached_packed_advance_commutes
#print axioms checked_segment_sound
#print axioms checked_segment_residual
#print axioms two_segments_compose
#print axioms literal_original_test

end E1052SessionA4gm.ExpectedTypes
