import lemmas.H3ResidualF2f3.Composition

/-! Explicit contracts for exact original-decoder composition. -/

open WitegForest H3ResidualF2f3

example : (Nat → Nat → Bool) → (Nat → Fraction) → Config →
    List (Nat × Option State) → Nat → Option Nat := @H3ResidualF2f3.residual

example : (Nat → Nat → Bool) → (Nat → Fraction) → Config →
    Nat → List (Nat × Option State) → Nat → Option (List (Nat × Option State) × Nat) :=
  @H3ResidualF2f3.advance

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (pending : List Item) (code : Nat) :
    advance P price c 0 pending code = some (pending, code) := rfl

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel code : Nat) : advance P price c (fuel + 1) [] code = some ([], code) := rfl

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel depth code : Nat) (rest : List Item) :
    advance P price c (fuel + 1) ((depth, none) :: rest) code = none := rfl

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel code : Nat) (s : State) (rest : List Item) :
    advance P price c (fuel + 1) ((0, some s) :: rest) code = none := rfl

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (depth : Nat) (s : State) (code : Nat) :
    residual P price c [(depth, some s)] code = WitegPricesRun.decode P price c depth s code :=
  H3ResidualF2f3.residual_singleton P price c depth s code

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (depth : Nat) (xs : List (Option State)) (rest : List Item) (code : Nat) :
    residual P price c (xs.map (fun x => (depth, x)) ++ rest) code =
      (WitegDirective.children (WitegPricesRun.decode P price c depth) xs code).bind
        (residual P price c rest) :=
  H3ResidualF2f3.child_splice P price c depth xs rest code

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (depth : Nat) (s : State) (code : Nat) :
    WitegPricesRun.decode P price c (depth + 1) s code =
      match WitegPricesRun.action P price c s (code % 9) with
      | .failed => none
      | .done => some (code / 9)
      | .next xs => WitegDirective.children (WitegPricesRun.decode P price c depth) xs (code / 9) :=
  H3ResidualF2f3.decode_succ P price c depth s code

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel : Nat) (pending : List Item) (code : Nat) (pending' : List Item) (code' : Nat)
    (h : advance P price c fuel pending code = some (pending', code')) :
    residual P price c pending code = residual P price c pending' code' :=
  H3ResidualF2f3.advance_preserves_residual P price c fuel pending code pending' code' h

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (a b : Nat) (pending middle final : List Item) (code middleCode finalCode : Nat)
    (h₁ : advance P price c a pending code = some (middle, middleCode))
    (h₂ : advance P price c b middle middleCode = some (final, finalCode)) :
    residual P price c pending code = residual P price c final finalCode :=
  H3ResidualF2f3.compose_segments P price c a b pending middle final code middleCode finalCode h₁ h₂

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel depth : Nat) (s : State) (code finalCode : Nat)
    (h : advance P price c fuel [(depth, some s)] code = some ([], finalCode)) :
    WitegPricesRun.decode P price c depth s code = some finalCode :=
  H3ResidualF2f3.decode_of_advance P price c fuel depth s code finalCode h

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel depth : Nat) (s : State) (code : Nat) (pending : List Item) (nextCode finalCode : Nat)
    (h : advance P price c fuel [(depth, some s)] code = some (pending, nextCode))
    (tail : residual P price c pending nextCode = some finalCode) :
    WitegPricesRun.decode P price c depth s code = some finalCode :=
  H3ResidualF2f3.decode_of_segment_and_residual P price c fuel depth s code pending nextCode finalCode h tail

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode) (cut code : Nat)
    (valid : (makeConfig w e mode).valid = true) (positive : 0 < w) (cutoff : 4 < cut)
    (denominator : 0 < (makeConfig w e mode).tailCap.den)
    (h : residual P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) [(e + 2, some ⟨2048, [31, 223, 607], Fraction.one⟩)] code = some 0) :
    WitegDyadicSingle.run P w e mode cut code = true :=
  H3ResidualF2f3.run_of_residual P w e mode cut code valid positive cutoff denominator h

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode) (cut code fuel : Nat)
    (valid : (makeConfig w e mode).valid = true) (positive : 0 < w) (cutoff : 4 < cut)
    (denominator : 0 < (makeConfig w e mode).tailCap.den)
    (h : advance P
      (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap (WitegDyadicFast.fastTable w e cut))
      (makeConfig w e mode) fuel [(e + 2, some ⟨2048, [31, 223, 607], Fraction.one⟩)] code = some ([], 0)) :
    WitegDyadicSingle.run P w e mode cut code = true :=
  H3ResidualF2f3.run_of_advance P w e mode cut code fuel valid positive cutoff denominator h

example (mode : Mode) (w cell : Nat)
    (valid : (makeConfig w 53 mode).valid = true) (positive : 0 < w)
    (cutoff : 4 < 2 ^ (cell % 128)) (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (h : residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode) [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (WitegNumericInstructions.expand (cell >>> 7)) = some 0) :
    WitegNumericInstructions.test mode w cell = true :=
  H3ResidualF2f3.test_of_residual mode w cell valid positive cutoff denominator h

example (mode : Mode) (w cell fuel : Nat)
    (valid : (makeConfig w 53 mode).valid = true) (positive : 0 < w)
    (cutoff : 4 < 2 ^ (cell % 128)) (denominator : 0 < (makeConfig w 53 mode).tailCap.den)
    (h : advance WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig w 53 mode).tailCap
        (WitegDyadicFast.fastTable w 53 (2 ^ (cell % 128))))
      (makeConfig w 53 mode) fuel [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]
      (WitegNumericInstructions.expand (cell >>> 7)) = some ([], 0)) :
    WitegNumericInstructions.test mode w cell = true :=
  H3ResidualF2f3.test_of_advance mode w cell fuel valid positive cutoff denominator h
