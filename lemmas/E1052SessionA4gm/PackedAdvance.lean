import lemmas.E1052SessionA4gm.Expand
import lemmas.H3SegmentedF2f3.Adapter

/-!
# Exact packed instruction residuals

The pending list, per-child depth, original action, configuration and prices
are unchanged. Only the instruction suffix remains in its original binary
packing between actions. The unconditional Option equality below retains
failed executions as well as successful and fuel-exhausted cursors.

Original search/action mathematics: witeg4 and the inherited contributors.
Original numeric verifier/certificates: d425 and credited contributors.
Packed worklist organization: ced9. Exact residual interface: f2f3.
Exact representation bridge: sess-20261214-0603-a4gm.
-/

namespace E1052SessionA4gm

open WitegForest WitegDirective WitegStrictPools H3ResidualF2f3

/-- Only the certificate-code field changes representation. -/
def expandCursor (cursor : Cursor) : Cursor :=
  (cursor.1, WitegNumericInstructions.expand cursor.2)

/-- Execute at most `fuel` original actions using the packed instruction suffix. -/
def packedAdvance (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    Nat → List Item → Nat → Option Cursor
  | 0, pending, word => some (pending, word)
  | _ + 1, [], word => some ([], word)
  | _ + 1, (_, none) :: _, _ => none
  | _ + 1, (0, some _) :: _, _ => none
  | fuel + 1, (depth + 1, some s) :: rest, word =>
    forceState s fun state => forceNat (tail word) fun nextWord =>
      match WitegPricesRun.action P price c state (digit word) with
      | .failed => none
      | .done => packedAdvance P price c fuel rest nextWord
      | .next xs =>
        packedAdvance P price c fuel (xs.map (fun x => (depth, x)) ++ rest) nextWord

/-- Exact equality for every input, including failures and fuel exhaustion. -/
theorem packedAdvance_exact (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel : Nat) (pending : List Item) (word : Nat) :
    (packedAdvance P price c fuel pending word).map expandCursor =
      advance P price c fuel pending (WitegNumericInstructions.expand word) := by
  induction fuel generalizing pending word with
  | zero => rfl
  | succ fuel ih =>
    cases pending with
    | nil => rfl
    | cons item rest =>
      rcases item with ⟨depth, child⟩
      cases child with
      | none => rfl
      | some s =>
        cases depth with
        | zero => rfl
        | succ depth =>
          simp only [packedAdvance, advance, forceState_eq, forceNat_eq,
            expand_div_nine, expand_mod_nine]
          cases ha : WitegPricesRun.action P price c s (digit word) with
          | failed => rfl
          | done => exact ih rest (tail word)
          | next xs => exact ih (xs.map (fun x => (depth, x)) ++ rest) (tail word)

/-- A concrete packed cursor equality is an equality of original cursors. -/
theorem packedAdvance_sound (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel : Nat) (pending : List Item) (word : Nat)
    (finish : Cursor)
    (h : packedAdvance P price c fuel pending word = some finish) :
    advance P price c fuel pending (WitegNumericInstructions.expand word) =
      some (expandCursor finish) := by
  have exactStep := packedAdvance_exact P price c fuel pending word
  rw [h] at exactStep
  exact exactStep.symm

/-- Preserve the complete residual denotation without reevaluating a segment. -/
theorem packedAdvance_preserves_residual (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel : Nat)
    (pending : List Item) (word : Nat) (finish : Cursor)
    (h : packedAdvance P price c fuel pending word = some finish) :
    residual P price c pending (WitegNumericInstructions.expand word) =
      residual P price c finish.1 (WitegNumericInstructions.expand finish.2) :=
  advance_preserves_residual P price c fuel pending _ finish.1 _
    (packedAdvance_sound P price c fuel pending word finish h)

/-- Independently checked packed segments compose through the original decoder. -/
theorem compose_packed_segments (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel₁ fuel₂ : Nat) (start middle finish : Cursor)
    (first : packedAdvance P price c fuel₁ start.1 start.2 = some middle)
    (second : packedAdvance P price c fuel₂ middle.1 middle.2 = some finish) :
    residual P price c start.1 (WitegNumericInstructions.expand start.2) =
      residual P price c finish.1 (WitegNumericInstructions.expand finish.2) :=
  (packedAdvance_preserves_residual P price c fuel₁ start.1 start.2 middle first).trans
    (packedAdvance_preserves_residual P price c fuel₂ middle.1 middle.2 finish second)

/-- Termination gives the original decoder's exact returned instruction code. -/
theorem packed_decode_of_advance (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel depth : Nat) (s : State) (word finalWord : Nat)
    (h : packedAdvance P price c fuel [(depth, some s)] word = some ([], finalWord)) :
    WitegPricesRun.decode P price c depth s (WitegNumericInstructions.expand word) =
      some (WitegNumericInstructions.expand finalWord) :=
  decode_of_advance P price c fuel depth s _ _
    (packedAdvance_sound P price c fuel [(depth, some s)] word ([], finalWord) h)

/-- Retain the original configuration forcing and exact price-cache wrapper. -/
def cachedPackedAdvance (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (word : Nat) : Option Cursor :=
  WitegDyadicDirective.forceConfig (makeConfig w e mode) fun c =>
    WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
        11 (e + 2 - 11) fun price =>
          packedAdvance P price c fuel pending word

theorem cachedPackedAdvance_eq (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (word : Nat) :
    cachedPackedAdvance P w e mode cut fuel pending word =
      packedAdvance P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) fuel pending word := by
  simp only [cachedPackedAdvance, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq]

theorem cachedPackedAdvance_exact (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (pending : List Item) (word : Nat) :
    (cachedPackedAdvance P w e mode cut fuel pending word).map expandCursor =
      H3SegmentedF2f3.cachedAdvance P w e mode cut fuel pending
        (WitegNumericInstructions.expand word) := by
  rw [cachedPackedAdvance_eq, H3SegmentedF2f3.cachedAdvance_eq]
  exact packedAdvance_exact P _ _ fuel pending word

/-- Check every stored field of the proposed packed endpoint constructively. -/
def checkPackedSegment (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor) : Bool :=
  decide (cachedPackedAdvance P w e mode cut fuel start.1 start.2 = some finish)

theorem checkPackedSegment_sound (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (start finish : Cursor)
    (h : checkPackedSegment P w e mode cut fuel start finish = true) :
    advance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel start.1 (WitegNumericInstructions.expand start.2) =
        some (expandCursor finish) := by
  have checked : cachedPackedAdvance P w e mode cut fuel start.1 start.2 = some finish :=
    of_decide_eq_true h
  rw [cachedPackedAdvance_eq] at checked
  exact packedAdvance_sound P _ _ fuel start.1 start.2 finish checked

theorem checkPackedSegment_preserves_residual (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (start finish : Cursor)
    (h : checkPackedSegment P w e mode cut fuel start finish = true) :
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) start.1 (WitegNumericInstructions.expand start.2) =
    residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) finish.1 (WitegNumericInstructions.expand finish.2) :=
  advance_preserves_residual P _ _ fuel start.1 _ finish.1 _
    (checkPackedSegment_sound P w e mode cut fuel start finish h)

/-- The result is the unchanged original packed test, with its original guards. -/
theorem packed_test_of_advance (mode : Mode) (w cell fuel : Nat)
    (valid : (makeConfig w 53 mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < 2 ^ (cell % 128))
    (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (h : packedAdvance WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode) fuel
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)] (cell >>> 7) = some ([], 0)) :
    WitegNumericInstructions.test mode w cell = true := by
  apply test_of_advance mode w cell fuel valid positive cutoff denominator
  have transported := packedAdvance_sound WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
      (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
    (makeConfig w 53 mode) fuel
    [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)] (cell >>> 7) ([], 0) h
  simpa only [expandCursor, expand_zero] using transported

end E1052SessionA4gm
