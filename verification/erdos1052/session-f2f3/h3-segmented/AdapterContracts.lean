import lemmas.H3SegmentedF2f3.Adapter

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

example : DecidableEq Fraction := fractionDecidableEq
example : DecidableEq State := stateDecidableEq
example : DecidableEq Cursor := cursorDecidableEq

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (code : Nat) :
    cachedAdvance P w e mode cut fuel pending code =
      WitegDyadicDirective.forceConfig (makeConfig w e mode) (fun c =>
        WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) (fun p =>
          WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
            11 (e + 2 - 11) (fun price => advance P price c fuel pending code))) := rfl

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (code : Nat) :
    cachedAdvance P w e mode cut fuel pending code =
      advance P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) fuel pending code :=
  cachedAdvance_eq P w e mode cut fuel pending code

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor) :
    checkSegment P w e mode cut fuel start finish =
      decide (cachedAdvance P w e mode cut fuel start.1 start.2 = some finish) := rfl

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor)
    (h : checkSegment P w e mode cut fuel start finish = true) :
    advance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel start.1 start.2 = some finish :=
  checkSegment_sound P w e mode cut fuel start finish h

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor)
    (h : checkSegment P w e mode cut fuel start finish = true) :
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) start.1 start.2 =
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) finish.1 finish.2 :=
  checkSegment_preserves_residual P w e mode cut fuel start finish h
