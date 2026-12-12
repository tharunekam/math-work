import lemmas.H3ResidualF2f3.Composition

/-!
# Cached, exactly checked segments for the original H3 decoder

The original configuration, packet, and price-cache wrappers are retained.
Their existing equality lemmas relate this evaluator to the frozen residual
interface. The equality procedures below inspect the actual stored fields.

Original search and certificates retain the credits in PureNumericDefault.
Exact residual interface and this adapter: sess-20261211-2242-f2f3.
-/

namespace H3SegmentedF2f3

open WitegForest H3ResidualF2f3

instance fractionDecidableEq : DecidableEq Fraction := fun a b =>
  if hn : a.num = b.num then
    if hd : a.den = b.den then
      isTrue (by cases a; cases b; cases hn; cases hd; rfl)
    else isFalse (fun h => hd (congrArg Fraction.den h))
  else isFalse (fun h => hn (congrArg Fraction.num h))

instance stateDecidableEq : DecidableEq State := fun a b =>
  if hl : a.lower = b.lower then
    if ht : a.tags = b.tags then
      if hr : a.ratio = b.ratio then
        isTrue (by cases a; cases b; cases hl; cases ht; cases hr; rfl)
      else isFalse (fun h => hr (congrArg State.ratio h))
    else isFalse (fun h => ht (congrArg State.tags h))
  else isFalse (fun h => hl (congrArg State.lower h))

/-- A constructive decision procedure on the full pending work and code. -/
def cursorDecidableEq : DecidableEq Cursor := inferInstance

/-- Preserve exactly the forcing and price caching of the original run. -/
def cachedAdvance (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (code : Nat) : Option Cursor :=
  WitegDyadicDirective.forceConfig (makeConfig w e mode) fun c =>
    WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
        11 (e + 2 - 11) fun price =>
          advance P price c fuel pending code

theorem cachedAdvance_eq (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (code : Nat) :
    cachedAdvance P w e mode cut fuel pending code =
      advance P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) fuel pending code := by
  simp only [cachedAdvance, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq]

/-- All fields of the proposed endpoint must agree with the actual result. -/
def checkSegment (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor) : Bool :=
  decide (cachedAdvance P w e mode cut fuel start.1 start.2 = some finish)

theorem checkSegment_sound (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor)
    (h : checkSegment P w e mode cut fuel start finish = true) :
    advance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel start.1 start.2 = some finish := by
  have checked : cachedAdvance P w e mode cut fuel start.1 start.2 = some finish :=
    of_decide_eq_true h
  rw [cachedAdvance_eq] at checked
  exact checked

theorem checkSegment_preserves_residual (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (start finish : Cursor)
    (h : checkSegment P w e mode cut fuel start finish = true) :
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) start.1 start.2 =
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) finish.1 finish.2 :=
  advance_preserves_residual P _ _ fuel start.1 start.2 finish.1 finish.2
    (checkSegment_sound P w e mode cut fuel start finish h)

end H3SegmentedF2f3
