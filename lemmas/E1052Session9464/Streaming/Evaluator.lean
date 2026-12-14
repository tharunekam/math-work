import E1052Session9464.Streaming.Action

/-!
# Exact streaming evaluator and original numeric-test bridge

Original numerical verifier and certificates: the contributors credited in
PureNumericDefault. Exact wrapper organization: sess-20261214-0558-9464,
scope stream_test_eq_9464.

The base-nine decoder, certificate expansion, search depth, initial state,
dyadic packet, price cache, and every Boolean guard are copied unchanged.
Only the action calls the separately proved streaming floor evaluator.
These equalities do not assert acceptance of any finite numeric row.
-/

namespace E1052Session9464.Streaming

open WitegForest WitegDirective WitegStrictPools
open WitegRawTerminals WitegDyadicDirective

/-- The original base-nine decoder with the exactly equal streaming action. -/
def decodeStream (F : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) : State → Nat → Option Nat :=
  Nat.rec (motive := fun _ => State → Nat → Option Nat) (fun _ _ => none)
    (fun _ go s bits =>
      forceState s fun state =>
        forceNat (bits / 9) fun tail =>
          match actionStream F price c state (bits % 9) with
          | .failed => none
          | .done => some tail
          | .next xs => children go xs tail)
    depth

/-- Equality includes every input state, certificate, and returned remainder. -/
theorem decode_stream_eq (F : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) :
    decodeStream F price c depth = WitegPricesRun.decode F price c depth := by
  simp only [decodeStream, WitegPricesRun.decode, action_stream_eq]
  rfl

/-- The original run setup and guards, using the exactly equal decoder. -/
def runStream (P : Nat → Nat → Bool) (w e : Nat) (m : Mode)
    (cut code : Nat) : Bool :=
  forceConfig (makeConfig w e m) fun c =>
    forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (valueAt c.tailCap p) 11 (e + 2 - 11) fun price =>
        c.valid && decide (0 < w ∧ 4 < cut ∧ 0 < c.tailCap.den) &&
        (decodeStream P price c (e + 2)
          ⟨2048, [31, 223, 607], Fraction.one⟩ code == some 0)

theorem run_stream_eq (P : Nat → Nat → Bool) (w e : Nat) (m : Mode)
    (cut code : Nat) :
    runStream P w e m cut code = WitegDyadicSingle.run P w e m cut code := by
  simp only [runStream, WitegDyadicSingle.run, decode_stream_eq]

/-- The original certificate split and expansion, with the equal run wrapper. -/
def testStream (mode : Mode) (w cell : Nat) : Bool :=
  runStream WitegSingleExceptions.filter w 53 mode
    (2^(cell % 128)) (WitegNumericInstructions.expand (cell >>> 7))

/-- Exact original numeric-test equality for all modes, bases, and certificates. -/
theorem test_stream_eq (mode : Mode) (w cell : Nat) :
    testStream mode w cell = WitegNumericInstructions.test mode w cell := by
  simp only [testStream, WitegNumericInstructions.test, run_stream_eq]

end E1052Session9464.Streaming
