import PureNumericDefault

/-!+# Exact residual composition for bounded H3 evaluation

The inherited original decoder remains the denotation of every pending item.
An exhausted segment returns all remaining work and certificate code; it is
not acceptance. Every original child and its remaining depth is retained.

Original search/action mathematics: witeg4 and the inherited contributors.
Original numeric verifier and certificates: d425 and credited contributors.
Worklist organization: ced9. Exact residual composition: sess-20261211-2242-f2f3.
-/

namespace H3ResidualF2f3

open WitegForest WitegDirective WitegStrictPools

abbrev Item := Nat × Option State
abbrev Cursor := List Item × Nat

/-- Execute the pending list using only the unchanged original decoder. -/
def residual (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    List Item → Nat → Option Nat
  | [], code => some code
  | (_, none) :: _, _ => none
  | (depth, some s) :: rest, code =>
    (WitegPricesRun.decode P price c depth s code).bind (residual P price c rest)

/-- Stop after at most `fuel` original actions, retaining the complete cursor. -/
def advance (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    Nat → List Item → Nat → Option Cursor
  | 0, pending, code => some (pending, code)
  | _ + 1, [], code => some ([], code)
  | _ + 1, (_, none) :: _, _ => none
  | _ + 1, (0, some _) :: _, _ => none
  | fuel + 1, (depth + 1, some s) :: rest, code =>
    forceState s fun state => forceNat (code / 9) fun tail =>
      match WitegPricesRun.action P price c state (code % 9) with
      | .failed => none
      | .done => advance P price c fuel rest tail
      | .next xs => advance P price c fuel (xs.map (fun x => (depth, x)) ++ rest) tail

theorem residual_singleton (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) (s : State) (code : Nat) :
    residual P price c [(depth, some s)] code =
      WitegPricesRun.decode P price c depth s code := by
  exact Option.bind_fun_some _

/-- Splicing all children is exactly the original child continuation. -/
theorem child_splice (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) (xs : List (Option State)) (rest : List Item)
    (code : Nat) :
    residual P price c (xs.map (fun x => (depth, x)) ++ rest) code =
      (children (WitegPricesRun.decode P price c depth) xs code).bind
        (residual P price c rest) := by
  induction xs generalizing code with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => rfl
    | some s =>
      simp only [List.map_cons, List.cons_append, residual, children]
      cases hd : WitegPricesRun.decode P price c depth s code with
      | none => rfl
      | some tail => exact ih tail

/-- The original decoder's forced arguments do not change its step equation. -/
theorem decode_succ (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (depth : Nat) (s : State) (code : Nat) :
    WitegPricesRun.decode P price c (depth + 1) s code =
      match WitegPricesRun.action P price c s (code % 9) with
      | .failed => none
      | .done => some (code / 9)
      | .next xs => children (WitegPricesRun.decode P price c depth) xs (code / 9) := by
  simp only [WitegPricesRun.decode, forceState_eq, forceNat_eq]
  rfl

/-- A checked finite segment preserves the exact residual computation. -/
theorem advance_preserves_residual (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel : Nat)
    (pending : List Item) (code : Nat) (pending' : List Item) (code' : Nat)
    (h : advance P price c fuel pending code = some (pending', code')) :
    residual P price c pending code = residual P price c pending' code' := by
  induction fuel generalizing pending code pending' code' with
  | zero =>
    cases h
    rfl
  | succ fuel ih =>
    cases pending with
    | nil =>
      cases h
      rfl
    | cons item rest =>
      rcases item with ⟨depth, child⟩
      cases child with
      | none => contradiction
      | some s =>
        cases depth with
        | zero => contradiction
        | succ depth =>
          simp only [advance, forceState_eq, forceNat_eq] at h
          cases ha : WitegPricesRun.action P price c s (code % 9) with
          | failed =>
            rw [ha] at h
            contradiction
          | done =>
            rw [ha] at h
            simp only [residual, decode_succ, ha, Option.bind_some]
            exact ih rest (code / 9) pending' code' h
          | next xs =>
            rw [ha] at h
            simp only [residual, decode_succ, ha]
            rw [← child_splice]
            exact ih (xs.map (fun x => (depth, x)) ++ rest) (code / 9) pending' code' h

/-- Two independently checked segments compose without evaluating their union. -/
theorem compose_segments (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel₁ fuel₂ : Nat) (pending middle final : List Item)
    (code middleCode finalCode : Nat)
    (first : advance P price c fuel₁ pending code = some (middle, middleCode))
    (second : advance P price c fuel₂ middle middleCode = some (final, finalCode)) :
    residual P price c pending code = residual P price c final finalCode :=
  (advance_preserves_residual P price c fuel₁ pending code middle middleCode first).trans
    (advance_preserves_residual P price c fuel₂ middle middleCode final finalCode second)

/-- A terminating segment yields the original decoder's exact returned code. -/
theorem decode_of_advance (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel depth : Nat) (s : State) (code finalCode : Nat)
    (h : advance P price c fuel [(depth, some s)] code = some ([], finalCode)) :
    WitegPricesRun.decode P price c depth s code = some finalCode := by
  have same := advance_preserves_residual P price c fuel [(depth, some s)] code [] finalCode h
  rw [residual_singleton] at same
  exact same

/-- Close a prior segment using any exact proof of the remaining decoder work. -/
theorem decode_of_segment_and_residual (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel depth : Nat) (s : State)
    (code : Nat) (pending : List Item) (nextCode finalCode : Nat)
    (segment : advance P price c fuel [(depth, some s)] code = some (pending, nextCode))
    (finish : residual P price c pending nextCode = some finalCode) :
    WitegPricesRun.decode P price c depth s code = some finalCode := by
  have same := advance_preserves_residual P price c fuel [(depth, some s)] code pending nextCode segment
  rw [residual_singleton] at same
  exact same.trans finish

/-- Composed residual completion restores the original Boolean run, with its
unchanged configuration checks and price expression. -/
theorem run_of_residual (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut code : Nat)
    (valid : (makeConfig w e mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < cut)
    (denominator : 0 < (makeConfig w e mode).tailCap.den)
    (h : residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode)
      [(e + 2, some ⟨2048, [31, 223, 607], Fraction.one⟩)] code = some 0) :
    WitegDyadicSingle.run P w e mode cut code = true := by
  rw [residual_singleton] at h
  simp only [WitegDyadicSingle.run, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨valid, positive, cutoff, denominator⟩, h⟩

/-- A terminating segment is a special case of exact residual completion. -/
theorem run_of_advance (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut code fuel : Nat)
    (valid : (makeConfig w e mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < cut)
    (denominator : 0 < (makeConfig w e mode).tailCap.den)
    (h : advance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
        (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel
      [(e + 2, some ⟨2048, [31, 223, 607], Fraction.one⟩)] code = some ([], 0)) :
    WitegDyadicSingle.run P w e mode cut code = true :=
  run_of_residual P w e mode cut code valid positive cutoff denominator
    (advance_preserves_residual P _ _ fuel _ code [] 0 h)

/-- Arbitrarily composed segment equalities conclude the unchanged packed
test directly; the combined segment need never be evaluated again. -/
theorem test_of_residual (mode : Mode) (w cell : Nat)
    (valid : (makeConfig w 53 mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < 2 ^ (cell % 128))
    (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (h : residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode)
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (WitegNumericInstructions.expand (cell >>> 7)) = some 0) :
    WitegNumericInstructions.test mode w cell = true :=
  run_of_residual WitegSingleExceptions.filter w 53 mode (2 ^ (cell % 128))
    (WitegNumericInstructions.expand (cell >>> 7)) valid positive cutoff denominator h

/-- The endpoint is the original exact packed test, not only search closure. -/
theorem test_of_advance (mode : Mode) (w cell fuel : Nat)
    (valid : (makeConfig w 53 mode).valid = true)
    (positive : 0 < w) (cutoff : 4 < 2 ^ (cell % 128))
    (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (h : advance WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode) fuel
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (WitegNumericInstructions.expand (cell >>> 7)) = some ([], 0)) :
    WitegNumericInstructions.test mode w cell = true :=
  run_of_advance WitegSingleExceptions.filter w 53 mode (2 ^ (cell % 128))
    (WitegNumericInstructions.expand (cell >>> 7)) fuel valid positive cutoff denominator h

end H3ResidualF2f3
