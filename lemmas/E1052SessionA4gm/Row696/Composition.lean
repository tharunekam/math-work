import lemmas.E1052SessionA4gm.PackedAdvance

/-!
# Composition of bounded packed instruction segments

Fuel addition is an exact bind equation, including failed actions, exhausted
fuel and an already empty worklist. Independently checked endpoints therefore
give one complete evaluator equality without executing the concatenation.

This is a generic interface for the owned row696 experiment. It does not
evaluate a literal row or assert a new accepted computation.
Exact composition: sess-20261214-0603-a4gm; inherited mathematics and evaluator
authorship remain as recorded in the imported source.
-/

namespace E1052SessionA4gm.Row696

open WitegForest WitegStrictPools H3ResidualF2f3

theorem packedAdvance_nil (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel word : Nat) :
    packedAdvance P price c fuel [] word = some ([], word) := by
  cases fuel <;> rfl

/-- Concatenating fuel exactly composes the complete returned cursors. -/
theorem packedAdvance_add (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (firstFuel secondFuel : Nat) (pending : List Item) (word : Nat) :
    packedAdvance P price c (firstFuel + secondFuel) pending word =
      (packedAdvance P price c firstFuel pending word).bind
        (fun middle => packedAdvance P price c secondFuel middle.1 middle.2) := by
  induction firstFuel generalizing pending word with
  | zero => simp only [Nat.zero_add, packedAdvance, Option.bind_some]
  | succ firstFuel ih =>
    rw [Nat.succ_add]
    cases pending with
    | nil => simp only [packedAdvance_nil, Option.bind_some]
    | cons item rest =>
      rcases item with ⟨depth, child⟩
      cases child with
      | none => rfl
      | some s =>
        cases depth with
        | zero => rfl
        | succ depth =>
          simp only [packedAdvance, forceState_eq, forceNat_eq]
          cases WitegPricesRun.action P price c s (digit word) with
          | failed => rfl
          | done => exact ih rest (tail word)
          | next xs => exact ih (xs.map (fun x => (depth, x)) ++ rest) (tail word)

/-- Join two proved endpoint equalities without reducing the combined run. -/
theorem packedAdvance_of_segments (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (firstFuel secondFuel : Nat)
    (start middle finish : Cursor)
    (first : packedAdvance P price c firstFuel start.1 start.2 = some middle)
    (second : packedAdvance P price c secondFuel middle.1 middle.2 = some finish) :
    packedAdvance P price c (firstFuel + secondFuel) start.1 start.2 = some finish := by
  rw [packedAdvance_add, first]
  exact second

/-- Recover the packed endpoint equality from its full-field Boolean check. -/
theorem packedAdvance_of_checkPackedSegment (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (start finish : Cursor)
    (h : checkPackedSegment P w e mode cut fuel start finish = true) :
    packedAdvance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel start.1 start.2 = some finish := by
  have checked : cachedPackedAdvance P w e mode cut fuel start.1 start.2 =
      some finish := of_decide_eq_true h
  rw [cachedPackedAdvance_eq] at checked
  exact checked

end E1052SessionA4gm.Row696
