import E1052Session9464.Streaming.ShortRaw

/-!
# Exact streaming pruning and action wrappers

Original numerical verifier: witeg4, d425, ced9, and the inherited contributors.
Exact streaming wrappers: sess-20261214-0558-9464,
scope stream_action_eq_9464.

The original forcing, branch tests, candidate list, and checkedNext computation
are retained. Only the short-floor evaluator is replaced by its literally equal
streaming implementation.
-/

namespace E1052Session9464.Streaming

open WitegForest WitegStrictPools WitegRawProducts
open WitegDirective WitegRejectedDispatch

/-- The original pruning test with the exact streaming short-floor evaluator. -/
def canPruneStream (F : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (s : State)
    (L k : Nat) : Bool :=
  forceFraction (price L) fun t =>
    (decide (2 ≤ L ∧ 0 < s.ratio.den ∧
      0 < c.base.den ∧ 0 < t.den)) &&
    forceFraction (shortRawStream F c L s.tags k) fun a =>
      (raw (raw (raw (raw Fraction.one s.ratio) c.base) t) a).lt target

theorem canPrune_stream_eq (F : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (s : State)
    (L k : Nat) :
    canPruneStream F price c s L k =
      WitegPricesRun.canPrune F price c s L k := by
  simp only [
    canPruneStream,
    WitegPricesRun.canPrune,
    shortRaw_stream_eq
  ]

/-- The original command computation with the exact streaming pruning test. -/
def actionStream (F : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (s : State)
    (digit : Nat) : Command :=
  if digit = 0 then
    if !s.ratio.lt target then .done else .failed
  else forceNat (jumpOf s) fun L =>
    if digit = 1 then
      if cutoff c L then .failed
      else forcePairs (WitegHotRun.cands F c L s.tags) fun xs =>
        .next (checkedNext s L xs)
    else if canPruneStream F price c s L (digit - 2) then
      .done
    else
      .failed

theorem action_stream_eq (F : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (s : State)
    (digit : Nat) :
    actionStream F price c s digit =
      WitegPricesRun.action F price c s digit := by
  simp only [
    actionStream,
    WitegPricesRun.action,
    canPrune_stream_eq
  ]

end E1052Session9464.Streaming
