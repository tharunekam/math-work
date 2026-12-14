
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


/-!
# Compact, exactly checked frontiers for the original H3 decoder

A path records an original action opcode and a zero-based child index at
each ancestor. Rebuilding that path retains every right sibling at every
ancestor. Earlier siblings are not asserted solved by the path: an exact
checked segment must establish the complete reconstructed endpoint.

Original action, price, and certificate mathematics retain the authorship in
PureNumericDefault. The residual interface and cached adapter retain f2f3's
authorship. Compact frontier reconstruction: sess-20261214-0600-9a73.
-/

namespace E1052Session9a73

open WitegForest H3ResidualF2f3

/-- Each pair is an original opcode and a zero-based selected child index. -/
abbrev Path := List (Nat × Nat)

/-- Reconstruct the current item and every pending right sibling.
No ancestor action may fail or close, and every selected child must exist. -/
def rebuild (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    Item → Path → Option (List Item)
  | root, [] => some [root]
  | (0, _), _ :: _ => none
  | (_, none), _ :: _ => none
  | (depth + 1, some s), (opcode, index) :: path =>
    WitegStrictPools.forceState s fun state =>
      match WitegPricesRun.action P price c state opcode with
      | .failed => none
      | .done => none
      | .next children =>
        (children[index]?).bind fun child =>
          (rebuild P price c (depth, child) path).map fun pending =>
            pending ++ (children.drop (index + 1)).map (fun x => (depth, x))

/-- `none` denotes the empty frontier; `some []` denotes the initial root. -/
def frontier (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (root : Item) (path : Option Path) : Option (List Item) :=
  match path with
  | none => some []
  | some path => rebuild P price c root path

private theorem selected_child {α : Type} (left : List α) (child : α)
    (right : List α) : (left ++ child :: right)[left.length]? = some child := by
  simp

private theorem right_siblings {α : Type} (left : List α) (child : α)
    (right : List α) : (left ++ child :: right).drop (left.length + 1) = right := by
  simp

/-- Selecting a child preserves exactly its recursively reconstructed work
followed by all original right siblings, in their original order. -/
theorem rebuild_of_child_split (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (depth : Nat) (s : State)
    (opcode : Nat) (left : List (Option State)) (child : Option State)
    (right : List (Option State)) (path : Path)
    (h : WitegPricesRun.action P price c s opcode = .next (left ++ child :: right)) :
    rebuild P price c (depth + 1, some s) ((opcode, left.length) :: path) =
      (rebuild P price c (depth, child) path).map
        (fun pending => pending ++ right.map (fun x => (depth, x))) := by
  simp only [rebuild, WitegStrictPools.forceState_eq, h,
    selected_child, right_siblings, Option.bind_some]

/-- Preserve the original forcing and price-cache wrappers during rebuilding. -/
def cachedFrontier (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut : Nat) (root : Item) (path : Option Path) : Option (List Item) :=
  WitegDyadicDirective.forceConfig (makeConfig w e mode) fun c =>
    WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
        11 (e + 2 - 11) fun price =>
          frontier P price c root path

theorem cachedFrontier_eq (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut : Nat) (root : Item) (path : Option Path) :
    cachedFrontier P w e mode cut root path =
      frontier P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root path := by
  simp only [cachedFrontier, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq]

/-- The exact original decoder denotation of a reconstructed frontier. -/
def frontierResidual (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (root : Item) (path : Option Path) (code : Nat) : Option Nat :=
  (frontier P price c root path).bind (fun pending => residual P price c pending code)

theorem frontierResidual_initial (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item) (code : Nat) :
    frontierResidual P price c root (some []) code =
      residual P price c [root] code := rfl

theorem frontierResidual_terminal (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item) (code : Nat) :
    frontierResidual P price c root none code = some code := rfl

/-- Invalid paths reject. Valid paths are checked against the entire original
advance result, including every state field, sibling, depth, and remaining code. -/
def checkFrontierSegment (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel : Nat) (root : Item) (startPath : Option Path)
    (startCode : Nat) (finishPath : Option Path) (finishCode : Nat) : Bool :=
  match frontier P price c root startPath with
  | none => false
  | some pending =>
    match frontier P price c root finishPath with
    | none => false
    | some final => decide (advance P price c fuel pending startCode = some (final, finishCode))

/-- Successful checks certify both full frontiers and the exact advance result. -/
theorem checkFrontierSegment_sound (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (h : checkFrontierSegment P price c fuel root startPath startCode finishPath finishCode = true) :
    ∃ pending final,
      frontier P price c root startPath = some pending ∧
      frontier P price c root finishPath = some final ∧
      advance P price c fuel pending startCode = some (final, finishCode) := by
  unfold checkFrontierSegment at h
  cases hs : frontier P price c root startPath with
  | none =>
    rw [hs] at h
    contradiction
  | some pending =>
    rw [hs] at h
    cases hf : frontier P price c root finishPath with
    | none =>
      rw [hf] at h
      contradiction
    | some final =>
      rw [hf] at h
      have checked : advance P price c fuel pending startCode = some (final, finishCode) :=
        of_decide_eq_true h
      exact ⟨pending, final, rfl, rfl, checked⟩

/-- A successful compact check is an exact equality of original decoder
denotations. A compact path by itself supplies no proof of skipped work. -/
theorem checkFrontierSegment_preserves_residual (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (h : checkFrontierSegment P price c fuel root startPath startCode finishPath finishCode = true) :
    frontierResidual P price c root startPath startCode =
      frontierResidual P price c root finishPath finishCode := by
  rcases checkFrontierSegment_sound P price c fuel root
    startPath startCode finishPath finishCode h with ⟨pending, final, hs, hf, checked⟩
  simpa only [frontierResidual, hs, hf, Option.bind_some] using
    advance_preserves_residual P price c fuel pending startCode final finishCode checked

/-- One shared original price cache serves both frontier reconstructions and
the original bounded evaluator. -/
def checkCachedFrontierSegment (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode)
    (cut fuel : Nat) (root : Item) (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat) : Bool :=
  WitegDyadicDirective.forceConfig (makeConfig w e mode) fun c =>
    WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
        11 (e + 2 - 11) fun price =>
          checkFrontierSegment P price c fuel root startPath startCode finishPath finishCode

theorem checkCachedFrontierSegment_eq (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat) :
    checkCachedFrontierSegment P w e mode cut fuel root startPath startCode finishPath finishCode =
      checkFrontierSegment P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) fuel root startPath startCode finishPath finishCode := by
  simp only [checkCachedFrontierSegment, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq]

theorem checkCachedFrontierSegment_preserves_residual (P : Nat → Nat → Bool)
    (w e : Nat) (mode : Mode) (cut fuel : Nat) (root : Item)
    (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (h : checkCachedFrontierSegment P w e mode cut fuel root
      startPath startCode finishPath finishCode = true) :
    frontierResidual P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root startPath startCode =
      frontierResidual P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root finishPath finishCode := by
  rw [checkCachedFrontierSegment_eq] at h
  exact checkFrontierSegment_preserves_residual P _ _ fuel root
    startPath startCode finishPath finishCode h

end E1052Session9a73


/-!
# Natural-number encoding of opcode-one frontier paths

The leading hexadecimal digit 1 is the terminal sentinel. Low digits are
decoded first, so zero child indices retain their exact positions. Zero encodes
the absent frontier, while 1 encodes the present empty path.

Integration encoding: sess-20261214-0606-b3e8. The original path semantics and
frontier reconstruction retain sess-20261214-0600-9a73's authorship.
-/

namespace E1052SessionB3e8.PackedPath

def decode (n : Nat) : Option (List (Nat × Nat)) :=
  if h : 16 ≤ n then
    (decode (n / 16)).map ((1, n % 16) :: ·)
  else if n = 1 then some [] else none
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) h) (by decide)

end E1052SessionB3e8.PackedPath


/- Exact original row841 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row841

open E1052SessionB3e8.PackedPath

def cell : Nat := 0x7ff7ff7ff6beafffbffefed6ebd7a00fd7468fd4dfaec758ddeb0006ba8eeaf407f680df6ba03d7d5d7b5f47adf7dbef57fdac060ffad46dd5ed07a09b136ef5d5bea30103b5bab83a37d7dad6dd0075a0e8f7defb7efb7df77fffd5a36fbebaffadda0038e83f5d77abbf7feaedbd5daf401dadd07efd47efd5d400775b6eededfdf7ddfebfa80fabbdf7aeaf58000000e80003a0eb6bffedd5da3fed1b67bf63dfbf7bfef4f7efdeffbaffbfead7fbfd5d4076b741fbf51fbf575000007571efa3dfb7ffdfff7c75fdff77fdbffefc75fdff77fdbffefdff7bfd7ffd501f577bef5d5ffff5bfffeb63f5df7dfbfdfef5ffff51d7bb5e9d75befbdb7ef5ffff576eedebfbdfdb40001fbea0ea0eb68edbaf836d1dbaf8375bbbfa8e83bb6f50001df5007eb75d40075b41d06dbfabb76c75dbb76c0075b4636f576ed8ebb76ed831db6bfaeaebaef1bdf77d4000768fb5c0603d077abd737b5d63ed7bb7dfdeffffbfeffbfbfffefbfefeff7fffdff7fffdf57fdff6bd576babbfbebfec77b5ff5680e3bfd5ddfeaf6f41ffab53c7eaeef7aba0dd6eeaeeebd5b5dda00c75daf7fd5adf5fdfd1eef57f5fd6ffabfeaffefefffbfafbb77fb740001ebd6d1f57404eb47ebd6d1f575efbfd6fadf7a37f6bf5776bfb5001d76fbefabafab7ebfeffbfed5b63b4075b46d3ddef47d7d5bb5d776bdebbdaf7f7bdff6000c6bd8f6edb537b5b4007bd41d7f50103d1f5d1efbfbd7fdbb7dead004fdfb5efab41f1bf7abfffeaebffefefffb1bdef577affefeb7a3fd1803b1babfebf6edbeb5f51c76b7f7fb7f6dd7af6fefa3feadeb7f7dff6ffbd5a03e83eb5f7df6faeac1f7ea37ab7df6f7d5baf56fbaffaad000380307abaeb7b1f6aeeddeadd6fad07afb58ed63b5dbeb7ddf407a3adb5b5df7aeaeafbfffdbd5f6d39
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (WitegForest.makeConfig 10321 53 .sixHoles) root path code

def path000 := decode 1
def path001 := decode 0x1d13001
def path002 := decode 0x1002101011
def path003 := decode 0x121201011
def path004 := decode 0x11101231201011
def path005 := decode 0x10011102011
def path006 := decode 0x1021102011
def path007 := decode 0x19031102011
def path008 := decode 0x1030101302011
def path009 := decode 0x1040101302011
def path010 := decode 0x112302011
def path011 := decode 0x101022302011
def path012 := decode 0x163001021
def path013 := decode 0x130163101021
def path014 := decode 0x12161201021
def path015 := decode 0x10322201021
def path016 := decode 0x11010160132201021
def path017 := decode 0x110030160132201021
def path018 := decode 0x104201021
def path019 := decode 0x1100b114201021
def path020 := decode 0x13224201021
def path021 := decode 0x19002034201021
def path022 := decode 0x110134201021
def path023 := decode 0x1234201021
def path024 := decode 0x10031010234201021
def path025 := decode 0x104131010234201021
def path026 := decode 0x130045201021
def path027 := decode 0x1111050110301021
def path028 := decode 0x111401021
def path029 := decode 0x12033401021
def path030 := decode 0x111163401021
def path031 := decode 0x131501021
def path032 := decode 0x111122501021
def path033 := decode 0x10111122501021
def path034 := decode 0x1020212122501021
def path035 := decode 0x11010601021
def path036 := decode 0x1120601021
def path037 := decode 0x12220601021
def path038 := decode 0x103320601021
def path039 := decode 0x12011021601021
def path040 := decode 0x102202021
def path041 := decode 0x11232202021
def path042 := decode 0x1200b332202021
def path043 := decode 0x1130033202021
def path044 := decode 0x11014053202021
def path045 := decode 0x15053202021
def path046 := decode 0x100505053202021
def path047 := decode 0x1150063202021
def path048 := decode 0x17001051063202021
def path049 := decode 0x1021302021
def path050 := decode 0x1700102302021
def path051 := decode 0x121502021
def path052 := decode 0x1310101171502021
def path053 := decode 0x1a400201171502021
def path054 := decode 0x1700201171502021
def path055 := decode 0x12c00201171502021
def path056 := decode 0x117d00201171502021
def path057 := decode 0x133f00201171502021
def path058 := decode 0x1250301171502021
def path059 := decode 0x110f0301171502021
def path060 := decode 0x1b2301171502021
def path061 := decode 0x11021171502021
def path062 := decode 0x121021171502021
def path063 := decode 0x111152021171502021
def path064 := decode 0x1372021171502021
def path065 := decode 0x10254021171502021
def path066 := decode 0x111074021171502021
def path067 := decode 0x1036021171502021
def path068 := decode 0x112171502021
def path069 := decode 0x12024171502021
def path070 := decode 0x11044024171502021
def path071 := decode 0x120036024171502021
def path072 := decode 0x1320602021
def path073 := decode 0x14004130602021
def path074 := decode 0x109014130602021
def path075 := decode 0x10e014130602021
def path076 := decode 0x13015130602021
def path077 := decode 0x1f015130602021
def path078 := decode 0x1f011230602021
def path079 := decode 0x103010330602021
def path080 := decode 0x1700041330602021
def path081 := decode 0x14310041330602021
def path082 := decode 0x132510041330602021
def path083 := decode 0x185610041330602021
def path084 := decode 0x143810041330602021
def path085 := decode 0x165910041330602021
def path086 := decode 0x112b10041330602021
def path087 := decode 0x1210102330602021
def path088 := decode 0x1502330602021
def path089 := decode 0x1000101103330602021
def path090 := decode 0x11301101103330602021
def path091 := decode 0x173501101103330602021
def path092 := decode 0x113701101103330602021
def path093 := decode 0x1000113330602021
def path094 := decode 0x141113330602021
def path095 := decode 0x121602021
def path096 := decode 0x14121602021
def path097 := decode 0x103104121602021
def path098 := decode 0x11225104121602021
def path099 := decode 0x130020221602021
def path100 := decode 0x10141602021
def path101 := decode 0x1190011141602021
def path102 := decode 0x110212141602021
def path103 := decode 0x11302602021
def path104 := decode 0x1a00102402602021
def path105 := decode 0x1510102402602021
def path106 := decode 0x100104402602021
def path107 := decode 0x1011101120502602021
def path108 := decode 0x10150502602021
def path109 := decode 0x1021011060502602021
def path110 := decode 0x1021130411060502602021
def path111 := decode 0x161012060502602021
def path112 := decode 0x13310160502602021
def path113 := decode 0x170502602021
def path114 := decode 0x10412021
def path115 := decode 0x1101121
def path116 := decode 0x1031222121
def path117 := decode 0x10304121
def path118 := decode 0x1b20111304121
def path119 := decode 0x1710121304121
def path120 := decode 0

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked060 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path060 (codeAt 1920) path061 (codeAt 1952) = true := by decide +kernel

theorem transition060 :
    R path060 (codeAt 1920) = R path061 (codeAt 1952) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path060 (codeAt 1920) path061 (codeAt 1952) checked060

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked000 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path000 (codeAt 0) path001 (codeAt 32) = true := by decide +kernel

theorem transition000 :
    R path000 (codeAt 0) = R path001 (codeAt 32) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path000 (codeAt 0) path001 (codeAt 32) checked000

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked119 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 29 root
    path119 (codeAt 3808) path120 (codeAt 3837) = true := by decide +kernel

theorem transition119 :
    R path119 (codeAt 3808) = R path120 (codeAt 3837) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 29 root
    path119 (codeAt 3808) path120 (codeAt 3837) checked119

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked001 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path001 (codeAt 32) path002 (codeAt 64) = true := by decide +kernel

theorem transition001 :
    R path001 (codeAt 32) = R path002 (codeAt 64) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path001 (codeAt 32) path002 (codeAt 64) checked001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked002 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path002 (codeAt 64) path003 (codeAt 96) = true := by decide +kernel

theorem transition002 :
    R path002 (codeAt 64) = R path003 (codeAt 96) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path002 (codeAt 64) path003 (codeAt 96) checked002

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked003 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path003 (codeAt 96) path004 (codeAt 128) = true := by decide +kernel

theorem transition003 :
    R path003 (codeAt 96) = R path004 (codeAt 128) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path003 (codeAt 96) path004 (codeAt 128) checked003

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked004 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) = true := by decide +kernel

theorem transition004 :
    R path004 (codeAt 128) = R path005 (codeAt 160) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) checked004

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked005 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path005 (codeAt 160) path006 (codeAt 192) = true := by decide +kernel

theorem transition005 :
    R path005 (codeAt 160) = R path006 (codeAt 192) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path005 (codeAt 160) path006 (codeAt 192) checked005

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked006 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path006 (codeAt 192) path007 (codeAt 224) = true := by decide +kernel

theorem transition006 :
    R path006 (codeAt 192) = R path007 (codeAt 224) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path006 (codeAt 192) path007 (codeAt 224) checked006

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked007 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path007 (codeAt 224) path008 (codeAt 256) = true := by decide +kernel

theorem transition007 :
    R path007 (codeAt 224) = R path008 (codeAt 256) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path007 (codeAt 224) path008 (codeAt 256) checked007

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked008 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path008 (codeAt 256) path009 (codeAt 288) = true := by decide +kernel

theorem transition008 :
    R path008 (codeAt 256) = R path009 (codeAt 288) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path008 (codeAt 256) path009 (codeAt 288) checked008

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked009 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path009 (codeAt 288) path010 (codeAt 320) = true := by decide +kernel

theorem transition009 :
    R path009 (codeAt 288) = R path010 (codeAt 320) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path009 (codeAt 288) path010 (codeAt 320) checked009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked010 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path010 (codeAt 320) path011 (codeAt 352) = true := by decide +kernel

theorem transition010 :
    R path010 (codeAt 320) = R path011 (codeAt 352) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path010 (codeAt 320) path011 (codeAt 352) checked010

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked011 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path011 (codeAt 352) path012 (codeAt 384) = true := by decide +kernel

theorem transition011 :
    R path011 (codeAt 352) = R path012 (codeAt 384) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path011 (codeAt 352) path012 (codeAt 384) checked011

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked012 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path012 (codeAt 384) path013 (codeAt 416) = true := by decide +kernel

theorem transition012 :
    R path012 (codeAt 384) = R path013 (codeAt 416) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path012 (codeAt 384) path013 (codeAt 416) checked012

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked013 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path013 (codeAt 416) path014 (codeAt 448) = true := by decide +kernel

theorem transition013 :
    R path013 (codeAt 416) = R path014 (codeAt 448) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path013 (codeAt 416) path014 (codeAt 448) checked013

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked014 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path014 (codeAt 448) path015 (codeAt 480) = true := by decide +kernel

theorem transition014 :
    R path014 (codeAt 448) = R path015 (codeAt 480) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path014 (codeAt 448) path015 (codeAt 480) checked014

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked015 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path015 (codeAt 480) path016 (codeAt 512) = true := by decide +kernel

theorem transition015 :
    R path015 (codeAt 480) = R path016 (codeAt 512) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path015 (codeAt 480) path016 (codeAt 512) checked015

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked016 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path016 (codeAt 512) path017 (codeAt 544) = true := by decide +kernel

theorem transition016 :
    R path016 (codeAt 512) = R path017 (codeAt 544) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path016 (codeAt 512) path017 (codeAt 544) checked016

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked017 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path017 (codeAt 544) path018 (codeAt 576) = true := by decide +kernel

theorem transition017 :
    R path017 (codeAt 544) = R path018 (codeAt 576) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path017 (codeAt 544) path018 (codeAt 576) checked017

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked018 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path018 (codeAt 576) path019 (codeAt 608) = true := by decide +kernel

theorem transition018 :
    R path018 (codeAt 576) = R path019 (codeAt 608) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path018 (codeAt 576) path019 (codeAt 608) checked018

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked019 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path019 (codeAt 608) path020 (codeAt 640) = true := by decide +kernel

theorem transition019 :
    R path019 (codeAt 608) = R path020 (codeAt 640) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path019 (codeAt 608) path020 (codeAt 640) checked019

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked020 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path020 (codeAt 640) path021 (codeAt 672) = true := by decide +kernel

theorem transition020 :
    R path020 (codeAt 640) = R path021 (codeAt 672) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path020 (codeAt 640) path021 (codeAt 672) checked020

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked021 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path021 (codeAt 672) path022 (codeAt 704) = true := by decide +kernel

theorem transition021 :
    R path021 (codeAt 672) = R path022 (codeAt 704) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path021 (codeAt 672) path022 (codeAt 704) checked021

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked022 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path022 (codeAt 704) path023 (codeAt 736) = true := by decide +kernel

theorem transition022 :
    R path022 (codeAt 704) = R path023 (codeAt 736) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path022 (codeAt 704) path023 (codeAt 736) checked022

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked023 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path023 (codeAt 736) path024 (codeAt 768) = true := by decide +kernel

theorem transition023 :
    R path023 (codeAt 736) = R path024 (codeAt 768) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path023 (codeAt 736) path024 (codeAt 768) checked023

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked024 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path024 (codeAt 768) path025 (codeAt 800) = true := by decide +kernel

theorem transition024 :
    R path024 (codeAt 768) = R path025 (codeAt 800) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path024 (codeAt 768) path025 (codeAt 800) checked024

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked025 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path025 (codeAt 800) path026 (codeAt 832) = true := by decide +kernel

theorem transition025 :
    R path025 (codeAt 800) = R path026 (codeAt 832) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path025 (codeAt 800) path026 (codeAt 832) checked025

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked026 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path026 (codeAt 832) path027 (codeAt 864) = true := by decide +kernel

theorem transition026 :
    R path026 (codeAt 832) = R path027 (codeAt 864) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path026 (codeAt 832) path027 (codeAt 864) checked026

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked027 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path027 (codeAt 864) path028 (codeAt 896) = true := by decide +kernel

theorem transition027 :
    R path027 (codeAt 864) = R path028 (codeAt 896) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path027 (codeAt 864) path028 (codeAt 896) checked027

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked028 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path028 (codeAt 896) path029 (codeAt 928) = true := by decide +kernel

theorem transition028 :
    R path028 (codeAt 896) = R path029 (codeAt 928) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path028 (codeAt 896) path029 (codeAt 928) checked028

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked029 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path029 (codeAt 928) path030 (codeAt 960) = true := by decide +kernel

theorem transition029 :
    R path029 (codeAt 928) = R path030 (codeAt 960) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path029 (codeAt 928) path030 (codeAt 960) checked029

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked030 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path030 (codeAt 960) path031 (codeAt 992) = true := by decide +kernel

theorem transition030 :
    R path030 (codeAt 960) = R path031 (codeAt 992) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path030 (codeAt 960) path031 (codeAt 992) checked030

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked031 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path031 (codeAt 992) path032 (codeAt 1024) = true := by decide +kernel

theorem transition031 :
    R path031 (codeAt 992) = R path032 (codeAt 1024) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path031 (codeAt 992) path032 (codeAt 1024) checked031

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked032 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path032 (codeAt 1024) path033 (codeAt 1056) = true := by decide +kernel

theorem transition032 :
    R path032 (codeAt 1024) = R path033 (codeAt 1056) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path032 (codeAt 1024) path033 (codeAt 1056) checked032

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked033 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path033 (codeAt 1056) path034 (codeAt 1088) = true := by decide +kernel

theorem transition033 :
    R path033 (codeAt 1056) = R path034 (codeAt 1088) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path033 (codeAt 1056) path034 (codeAt 1088) checked033

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked034 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path034 (codeAt 1088) path035 (codeAt 1120) = true := by decide +kernel

theorem transition034 :
    R path034 (codeAt 1088) = R path035 (codeAt 1120) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path034 (codeAt 1088) path035 (codeAt 1120) checked034

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked035 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path035 (codeAt 1120) path036 (codeAt 1152) = true := by decide +kernel

theorem transition035 :
    R path035 (codeAt 1120) = R path036 (codeAt 1152) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path035 (codeAt 1120) path036 (codeAt 1152) checked035

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked036 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path036 (codeAt 1152) path037 (codeAt 1184) = true := by decide +kernel

theorem transition036 :
    R path036 (codeAt 1152) = R path037 (codeAt 1184) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path036 (codeAt 1152) path037 (codeAt 1184) checked036

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked037 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path037 (codeAt 1184) path038 (codeAt 1216) = true := by decide +kernel

theorem transition037 :
    R path037 (codeAt 1184) = R path038 (codeAt 1216) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path037 (codeAt 1184) path038 (codeAt 1216) checked037

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked038 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path038 (codeAt 1216) path039 (codeAt 1248) = true := by decide +kernel

theorem transition038 :
    R path038 (codeAt 1216) = R path039 (codeAt 1248) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path038 (codeAt 1216) path039 (codeAt 1248) checked038

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked039 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path039 (codeAt 1248) path040 (codeAt 1280) = true := by decide +kernel

theorem transition039 :
    R path039 (codeAt 1248) = R path040 (codeAt 1280) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path039 (codeAt 1248) path040 (codeAt 1280) checked039

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked040 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path040 (codeAt 1280) path041 (codeAt 1312) = true := by decide +kernel

theorem transition040 :
    R path040 (codeAt 1280) = R path041 (codeAt 1312) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path040 (codeAt 1280) path041 (codeAt 1312) checked040

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked041 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path041 (codeAt 1312) path042 (codeAt 1344) = true := by decide +kernel

theorem transition041 :
    R path041 (codeAt 1312) = R path042 (codeAt 1344) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path041 (codeAt 1312) path042 (codeAt 1344) checked041

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked042 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path042 (codeAt 1344) path043 (codeAt 1376) = true := by decide +kernel

theorem transition042 :
    R path042 (codeAt 1344) = R path043 (codeAt 1376) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path042 (codeAt 1344) path043 (codeAt 1376) checked042

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked043 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path043 (codeAt 1376) path044 (codeAt 1408) = true := by decide +kernel

theorem transition043 :
    R path043 (codeAt 1376) = R path044 (codeAt 1408) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path043 (codeAt 1376) path044 (codeAt 1408) checked043

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked044 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path044 (codeAt 1408) path045 (codeAt 1440) = true := by decide +kernel

theorem transition044 :
    R path044 (codeAt 1408) = R path045 (codeAt 1440) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path044 (codeAt 1408) path045 (codeAt 1440) checked044

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked045 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path045 (codeAt 1440) path046 (codeAt 1472) = true := by decide +kernel

theorem transition045 :
    R path045 (codeAt 1440) = R path046 (codeAt 1472) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path045 (codeAt 1440) path046 (codeAt 1472) checked045

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked046 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path046 (codeAt 1472) path047 (codeAt 1504) = true := by decide +kernel

theorem transition046 :
    R path046 (codeAt 1472) = R path047 (codeAt 1504) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path046 (codeAt 1472) path047 (codeAt 1504) checked046

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked047 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path047 (codeAt 1504) path048 (codeAt 1536) = true := by decide +kernel

theorem transition047 :
    R path047 (codeAt 1504) = R path048 (codeAt 1536) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path047 (codeAt 1504) path048 (codeAt 1536) checked047

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked048 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path048 (codeAt 1536) path049 (codeAt 1568) = true := by decide +kernel

theorem transition048 :
    R path048 (codeAt 1536) = R path049 (codeAt 1568) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path048 (codeAt 1536) path049 (codeAt 1568) checked048

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked049 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path049 (codeAt 1568) path050 (codeAt 1600) = true := by decide +kernel

theorem transition049 :
    R path049 (codeAt 1568) = R path050 (codeAt 1600) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path049 (codeAt 1568) path050 (codeAt 1600) checked049

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked050 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path050 (codeAt 1600) path051 (codeAt 1632) = true := by decide +kernel

theorem transition050 :
    R path050 (codeAt 1600) = R path051 (codeAt 1632) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path050 (codeAt 1600) path051 (codeAt 1632) checked050

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked051 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path051 (codeAt 1632) path052 (codeAt 1664) = true := by decide +kernel

theorem transition051 :
    R path051 (codeAt 1632) = R path052 (codeAt 1664) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path051 (codeAt 1632) path052 (codeAt 1664) checked051

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked052 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path052 (codeAt 1664) path053 (codeAt 1696) = true := by decide +kernel

theorem transition052 :
    R path052 (codeAt 1664) = R path053 (codeAt 1696) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path052 (codeAt 1664) path053 (codeAt 1696) checked052

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked053 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path053 (codeAt 1696) path054 (codeAt 1728) = true := by decide +kernel

theorem transition053 :
    R path053 (codeAt 1696) = R path054 (codeAt 1728) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path053 (codeAt 1696) path054 (codeAt 1728) checked053

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked054 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path054 (codeAt 1728) path055 (codeAt 1760) = true := by decide +kernel

theorem transition054 :
    R path054 (codeAt 1728) = R path055 (codeAt 1760) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path054 (codeAt 1728) path055 (codeAt 1760) checked054

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked055 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path055 (codeAt 1760) path056 (codeAt 1792) = true := by decide +kernel

theorem transition055 :
    R path055 (codeAt 1760) = R path056 (codeAt 1792) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path055 (codeAt 1760) path056 (codeAt 1792) checked055

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked056 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path056 (codeAt 1792) path057 (codeAt 1824) = true := by decide +kernel

theorem transition056 :
    R path056 (codeAt 1792) = R path057 (codeAt 1824) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path056 (codeAt 1792) path057 (codeAt 1824) checked056

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked057 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path057 (codeAt 1824) path058 (codeAt 1856) = true := by decide +kernel

theorem transition057 :
    R path057 (codeAt 1824) = R path058 (codeAt 1856) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path057 (codeAt 1824) path058 (codeAt 1856) checked057

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked058 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path058 (codeAt 1856) path059 (codeAt 1888) = true := by decide +kernel

theorem transition058 :
    R path058 (codeAt 1856) = R path059 (codeAt 1888) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path058 (codeAt 1856) path059 (codeAt 1888) checked058

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked059 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path059 (codeAt 1888) path060 (codeAt 1920) = true := by decide +kernel

theorem transition059 :
    R path059 (codeAt 1888) = R path060 (codeAt 1920) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path059 (codeAt 1888) path060 (codeAt 1920) checked059

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked061 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path061 (codeAt 1952) path062 (codeAt 1984) = true := by decide +kernel

theorem transition061 :
    R path061 (codeAt 1952) = R path062 (codeAt 1984) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path061 (codeAt 1952) path062 (codeAt 1984) checked061

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked062 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path062 (codeAt 1984) path063 (codeAt 2016) = true := by decide +kernel

theorem transition062 :
    R path062 (codeAt 1984) = R path063 (codeAt 2016) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path062 (codeAt 1984) path063 (codeAt 2016) checked062

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked063 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path063 (codeAt 2016) path064 (codeAt 2048) = true := by decide +kernel

theorem transition063 :
    R path063 (codeAt 2016) = R path064 (codeAt 2048) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path063 (codeAt 2016) path064 (codeAt 2048) checked063

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked064 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path064 (codeAt 2048) path065 (codeAt 2080) = true := by decide +kernel

theorem transition064 :
    R path064 (codeAt 2048) = R path065 (codeAt 2080) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path064 (codeAt 2048) path065 (codeAt 2080) checked064

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked065 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path065 (codeAt 2080) path066 (codeAt 2112) = true := by decide +kernel

theorem transition065 :
    R path065 (codeAt 2080) = R path066 (codeAt 2112) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path065 (codeAt 2080) path066 (codeAt 2112) checked065

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked066 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path066 (codeAt 2112) path067 (codeAt 2144) = true := by decide +kernel

theorem transition066 :
    R path066 (codeAt 2112) = R path067 (codeAt 2144) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path066 (codeAt 2112) path067 (codeAt 2144) checked066

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked067 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path067 (codeAt 2144) path068 (codeAt 2176) = true := by decide +kernel

theorem transition067 :
    R path067 (codeAt 2144) = R path068 (codeAt 2176) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path067 (codeAt 2144) path068 (codeAt 2176) checked067

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked068 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path068 (codeAt 2176) path069 (codeAt 2208) = true := by decide +kernel

theorem transition068 :
    R path068 (codeAt 2176) = R path069 (codeAt 2208) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path068 (codeAt 2176) path069 (codeAt 2208) checked068

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked069 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path069 (codeAt 2208) path070 (codeAt 2240) = true := by decide +kernel

theorem transition069 :
    R path069 (codeAt 2208) = R path070 (codeAt 2240) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path069 (codeAt 2208) path070 (codeAt 2240) checked069

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked070 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path070 (codeAt 2240) path071 (codeAt 2272) = true := by decide +kernel

theorem transition070 :
    R path070 (codeAt 2240) = R path071 (codeAt 2272) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path070 (codeAt 2240) path071 (codeAt 2272) checked070

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked071 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path071 (codeAt 2272) path072 (codeAt 2304) = true := by decide +kernel

theorem transition071 :
    R path071 (codeAt 2272) = R path072 (codeAt 2304) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path071 (codeAt 2272) path072 (codeAt 2304) checked071

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked072 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path072 (codeAt 2304) path073 (codeAt 2336) = true := by decide +kernel

theorem transition072 :
    R path072 (codeAt 2304) = R path073 (codeAt 2336) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path072 (codeAt 2304) path073 (codeAt 2336) checked072

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked073 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path073 (codeAt 2336) path074 (codeAt 2368) = true := by decide +kernel

theorem transition073 :
    R path073 (codeAt 2336) = R path074 (codeAt 2368) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path073 (codeAt 2336) path074 (codeAt 2368) checked073

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked074 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path074 (codeAt 2368) path075 (codeAt 2400) = true := by decide +kernel

theorem transition074 :
    R path074 (codeAt 2368) = R path075 (codeAt 2400) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path074 (codeAt 2368) path075 (codeAt 2400) checked074

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked075 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path075 (codeAt 2400) path076 (codeAt 2432) = true := by decide +kernel

theorem transition075 :
    R path075 (codeAt 2400) = R path076 (codeAt 2432) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path075 (codeAt 2400) path076 (codeAt 2432) checked075

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked076 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path076 (codeAt 2432) path077 (codeAt 2464) = true := by decide +kernel

theorem transition076 :
    R path076 (codeAt 2432) = R path077 (codeAt 2464) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path076 (codeAt 2432) path077 (codeAt 2464) checked076

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked077 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path077 (codeAt 2464) path078 (codeAt 2496) = true := by decide +kernel

theorem transition077 :
    R path077 (codeAt 2464) = R path078 (codeAt 2496) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path077 (codeAt 2464) path078 (codeAt 2496) checked077

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked078 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path078 (codeAt 2496) path079 (codeAt 2528) = true := by decide +kernel

theorem transition078 :
    R path078 (codeAt 2496) = R path079 (codeAt 2528) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path078 (codeAt 2496) path079 (codeAt 2528) checked078

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked079 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path079 (codeAt 2528) path080 (codeAt 2560) = true := by decide +kernel

theorem transition079 :
    R path079 (codeAt 2528) = R path080 (codeAt 2560) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path079 (codeAt 2528) path080 (codeAt 2560) checked079

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked080 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path080 (codeAt 2560) path081 (codeAt 2592) = true := by decide +kernel

theorem transition080 :
    R path080 (codeAt 2560) = R path081 (codeAt 2592) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path080 (codeAt 2560) path081 (codeAt 2592) checked080

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked081 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path081 (codeAt 2592) path082 (codeAt 2624) = true := by decide +kernel

theorem transition081 :
    R path081 (codeAt 2592) = R path082 (codeAt 2624) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path081 (codeAt 2592) path082 (codeAt 2624) checked081

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked082 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path082 (codeAt 2624) path083 (codeAt 2656) = true := by decide +kernel

theorem transition082 :
    R path082 (codeAt 2624) = R path083 (codeAt 2656) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path082 (codeAt 2624) path083 (codeAt 2656) checked082

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked083 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path083 (codeAt 2656) path084 (codeAt 2688) = true := by decide +kernel

theorem transition083 :
    R path083 (codeAt 2656) = R path084 (codeAt 2688) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path083 (codeAt 2656) path084 (codeAt 2688) checked083

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked084 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path084 (codeAt 2688) path085 (codeAt 2720) = true := by decide +kernel

theorem transition084 :
    R path084 (codeAt 2688) = R path085 (codeAt 2720) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path084 (codeAt 2688) path085 (codeAt 2720) checked084

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked085 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path085 (codeAt 2720) path086 (codeAt 2752) = true := by decide +kernel

theorem transition085 :
    R path085 (codeAt 2720) = R path086 (codeAt 2752) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path085 (codeAt 2720) path086 (codeAt 2752) checked085

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked086 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path086 (codeAt 2752) path087 (codeAt 2784) = true := by decide +kernel

theorem transition086 :
    R path086 (codeAt 2752) = R path087 (codeAt 2784) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path086 (codeAt 2752) path087 (codeAt 2784) checked086

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked087 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path087 (codeAt 2784) path088 (codeAt 2816) = true := by decide +kernel

theorem transition087 :
    R path087 (codeAt 2784) = R path088 (codeAt 2816) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path087 (codeAt 2784) path088 (codeAt 2816) checked087

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked088 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path088 (codeAt 2816) path089 (codeAt 2848) = true := by decide +kernel

theorem transition088 :
    R path088 (codeAt 2816) = R path089 (codeAt 2848) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path088 (codeAt 2816) path089 (codeAt 2848) checked088

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked089 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path089 (codeAt 2848) path090 (codeAt 2880) = true := by decide +kernel

theorem transition089 :
    R path089 (codeAt 2848) = R path090 (codeAt 2880) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path089 (codeAt 2848) path090 (codeAt 2880) checked089

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked090 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path090 (codeAt 2880) path091 (codeAt 2912) = true := by decide +kernel

theorem transition090 :
    R path090 (codeAt 2880) = R path091 (codeAt 2912) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path090 (codeAt 2880) path091 (codeAt 2912) checked090

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked091 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path091 (codeAt 2912) path092 (codeAt 2944) = true := by decide +kernel

theorem transition091 :
    R path091 (codeAt 2912) = R path092 (codeAt 2944) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path091 (codeAt 2912) path092 (codeAt 2944) checked091

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked092 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path092 (codeAt 2944) path093 (codeAt 2976) = true := by decide +kernel

theorem transition092 :
    R path092 (codeAt 2944) = R path093 (codeAt 2976) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path092 (codeAt 2944) path093 (codeAt 2976) checked092

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked093 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path093 (codeAt 2976) path094 (codeAt 3008) = true := by decide +kernel

theorem transition093 :
    R path093 (codeAt 2976) = R path094 (codeAt 3008) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path093 (codeAt 2976) path094 (codeAt 3008) checked093

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked094 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path094 (codeAt 3008) path095 (codeAt 3040) = true := by decide +kernel

theorem transition094 :
    R path094 (codeAt 3008) = R path095 (codeAt 3040) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path094 (codeAt 3008) path095 (codeAt 3040) checked094

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked095 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path095 (codeAt 3040) path096 (codeAt 3072) = true := by decide +kernel

theorem transition095 :
    R path095 (codeAt 3040) = R path096 (codeAt 3072) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path095 (codeAt 3040) path096 (codeAt 3072) checked095

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked096 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path096 (codeAt 3072) path097 (codeAt 3104) = true := by decide +kernel

theorem transition096 :
    R path096 (codeAt 3072) = R path097 (codeAt 3104) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path096 (codeAt 3072) path097 (codeAt 3104) checked096

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked097 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path097 (codeAt 3104) path098 (codeAt 3136) = true := by decide +kernel

theorem transition097 :
    R path097 (codeAt 3104) = R path098 (codeAt 3136) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path097 (codeAt 3104) path098 (codeAt 3136) checked097

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked098 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path098 (codeAt 3136) path099 (codeAt 3168) = true := by decide +kernel

theorem transition098 :
    R path098 (codeAt 3136) = R path099 (codeAt 3168) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path098 (codeAt 3136) path099 (codeAt 3168) checked098

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked099 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path099 (codeAt 3168) path100 (codeAt 3200) = true := by decide +kernel

theorem transition099 :
    R path099 (codeAt 3168) = R path100 (codeAt 3200) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path099 (codeAt 3168) path100 (codeAt 3200) checked099

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked100 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path100 (codeAt 3200) path101 (codeAt 3232) = true := by decide +kernel

theorem transition100 :
    R path100 (codeAt 3200) = R path101 (codeAt 3232) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path100 (codeAt 3200) path101 (codeAt 3232) checked100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked101 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path101 (codeAt 3232) path102 (codeAt 3264) = true := by decide +kernel

theorem transition101 :
    R path101 (codeAt 3232) = R path102 (codeAt 3264) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path101 (codeAt 3232) path102 (codeAt 3264) checked101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked102 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path102 (codeAt 3264) path103 (codeAt 3296) = true := by decide +kernel

theorem transition102 :
    R path102 (codeAt 3264) = R path103 (codeAt 3296) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path102 (codeAt 3264) path103 (codeAt 3296) checked102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked103 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path103 (codeAt 3296) path104 (codeAt 3328) = true := by decide +kernel

theorem transition103 :
    R path103 (codeAt 3296) = R path104 (codeAt 3328) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path103 (codeAt 3296) path104 (codeAt 3328) checked103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked104 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path104 (codeAt 3328) path105 (codeAt 3360) = true := by decide +kernel

theorem transition104 :
    R path104 (codeAt 3328) = R path105 (codeAt 3360) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path104 (codeAt 3328) path105 (codeAt 3360) checked104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked105 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path105 (codeAt 3360) path106 (codeAt 3392) = true := by decide +kernel

theorem transition105 :
    R path105 (codeAt 3360) = R path106 (codeAt 3392) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path105 (codeAt 3360) path106 (codeAt 3392) checked105

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked106 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path106 (codeAt 3392) path107 (codeAt 3424) = true := by decide +kernel

theorem transition106 :
    R path106 (codeAt 3392) = R path107 (codeAt 3424) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path106 (codeAt 3392) path107 (codeAt 3424) checked106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked107 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path107 (codeAt 3424) path108 (codeAt 3456) = true := by decide +kernel

theorem transition107 :
    R path107 (codeAt 3424) = R path108 (codeAt 3456) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path107 (codeAt 3424) path108 (codeAt 3456) checked107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked108 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path108 (codeAt 3456) path109 (codeAt 3488) = true := by decide +kernel

theorem transition108 :
    R path108 (codeAt 3456) = R path109 (codeAt 3488) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path108 (codeAt 3456) path109 (codeAt 3488) checked108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked109 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path109 (codeAt 3488) path110 (codeAt 3520) = true := by decide +kernel

theorem transition109 :
    R path109 (codeAt 3488) = R path110 (codeAt 3520) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path109 (codeAt 3488) path110 (codeAt 3520) checked109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked110 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path110 (codeAt 3520) path111 (codeAt 3552) = true := by decide +kernel

theorem transition110 :
    R path110 (codeAt 3520) = R path111 (codeAt 3552) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path110 (codeAt 3520) path111 (codeAt 3552) checked110

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked111 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path111 (codeAt 3552) path112 (codeAt 3584) = true := by decide +kernel

theorem transition111 :
    R path111 (codeAt 3552) = R path112 (codeAt 3584) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path111 (codeAt 3552) path112 (codeAt 3584) checked111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked112 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path112 (codeAt 3584) path113 (codeAt 3616) = true := by decide +kernel

theorem transition112 :
    R path112 (codeAt 3584) = R path113 (codeAt 3616) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path112 (codeAt 3584) path113 (codeAt 3616) checked112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked113 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path113 (codeAt 3616) path114 (codeAt 3648) = true := by decide +kernel

theorem transition113 :
    R path113 (codeAt 3616) = R path114 (codeAt 3648) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path113 (codeAt 3616) path114 (codeAt 3648) checked113

end E1052Session9a73.Row841


namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked114 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path114 (codeAt 3648) path115 (codeAt 3680) = true := by decide +kernel

theorem transition114 :
    R path114 (codeAt 3648) = R path115 (codeAt 3680) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path114 (codeAt 3648) path115 (codeAt 3680) checked114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked115 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path115 (codeAt 3680) path116 (codeAt 3712) = true := by decide +kernel

theorem transition115 :
    R path115 (codeAt 3680) = R path116 (codeAt 3712) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path115 (codeAt 3680) path116 (codeAt 3712) checked115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked116 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path116 (codeAt 3712) path117 (codeAt 3744) = true := by decide +kernel

theorem transition116 :
    R path116 (codeAt 3712) = R path117 (codeAt 3744) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path116 (codeAt 3712) path117 (codeAt 3744) checked116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked117 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path117 (codeAt 3744) path118 (codeAt 3776) = true := by decide +kernel

theorem transition117 :
    R path117 (codeAt 3744) = R path118 (codeAt 3776) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path117 (codeAt 3744) path118 (codeAt 3776) checked117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked118 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path118 (codeAt 3776) path119 (codeAt 3808) = true := by decide +kernel

theorem transition118 :
    R path118 (codeAt 3776) = R path119 (codeAt 3808) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path118 (codeAt 3776) path119 (codeAt 3808) checked118

end E1052Session9a73.Row841

/-!
# Complete original six-hole row 10321 from exact bounded segments

Session sess-20261214-0600-9a73 composes all 120 original-decoder transitions.
The total is 3837 actions, including the four zero opcodes after the 3833
explicitly encoded base-nine digits. The paths and numeric code are checked
at every segment; no unproved numerical premise enters this theorem.

Original mathematics, numeric verifier and certificate retain the authorship
recorded in PureNumericDefault and ced9's original CellSixHoles10321 source.
-/

namespace E1052Session9a73.Row841

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

/-- Symbolic endpoint transport keeps the exact frontier and both codes
explicit, without unfolding the original numerical run during assembly. -/
private theorem finish_frontier (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item)
    (start finish : Option Path) (initial startCode finishCode : Nat)
    (hs : start = some []) (hf : finish = none)
    (hc : startCode = initial) (hz : finishCode = 0)
    (h : frontierResidual P price c root start startCode =
      frontierResidual P price c root finish finishCode) :
    residual P price c [root] initial = some 0 := by
  subst start
  subst finish
  subst startCode
  subst finishCode
  exact (frontierResidual_initial P price c root initial).symm.trans
    (h.trans (frontierResidual_terminal P price c root 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem configuration_valid : (makeConfig 10321 53 .sixHoles).valid = true := by
  decide +kernel

theorem base_positive : 0 < (10321 : Nat) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cutoff_gt_four : 4 < cut := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem denominator_positive : 0 < (makeConfig 10321 53 .sixHoles).tailCap.den := by
  decide +kernel

theorem initial_code : codeAt 0 = initialCode := by
  simp only [codeAt, Nat.pow_zero, Nat.div_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem terminal_code : codeAt 3837 = 0 := by decide +kernel

/-- Every segment participates, ending only after all 3837 original actions. -/
theorem complete_frontier : R path000 (codeAt 0) = R path120 (codeAt 3837) := by
  calc
    R path000 (codeAt 0) = R path001 (codeAt 32) := transition000
    _ = R path002 (codeAt 64) := transition001
    _ = R path003 (codeAt 96) := transition002
    _ = R path004 (codeAt 128) := transition003
    _ = R path005 (codeAt 160) := transition004
    _ = R path006 (codeAt 192) := transition005
    _ = R path007 (codeAt 224) := transition006
    _ = R path008 (codeAt 256) := transition007
    _ = R path009 (codeAt 288) := transition008
    _ = R path010 (codeAt 320) := transition009
    _ = R path011 (codeAt 352) := transition010
    _ = R path012 (codeAt 384) := transition011
    _ = R path013 (codeAt 416) := transition012
    _ = R path014 (codeAt 448) := transition013
    _ = R path015 (codeAt 480) := transition014
    _ = R path016 (codeAt 512) := transition015
    _ = R path017 (codeAt 544) := transition016
    _ = R path018 (codeAt 576) := transition017
    _ = R path019 (codeAt 608) := transition018
    _ = R path020 (codeAt 640) := transition019
    _ = R path021 (codeAt 672) := transition020
    _ = R path022 (codeAt 704) := transition021
    _ = R path023 (codeAt 736) := transition022
    _ = R path024 (codeAt 768) := transition023
    _ = R path025 (codeAt 800) := transition024
    _ = R path026 (codeAt 832) := transition025
    _ = R path027 (codeAt 864) := transition026
    _ = R path028 (codeAt 896) := transition027
    _ = R path029 (codeAt 928) := transition028
    _ = R path030 (codeAt 960) := transition029
    _ = R path031 (codeAt 992) := transition030
    _ = R path032 (codeAt 1024) := transition031
    _ = R path033 (codeAt 1056) := transition032
    _ = R path034 (codeAt 1088) := transition033
    _ = R path035 (codeAt 1120) := transition034
    _ = R path036 (codeAt 1152) := transition035
    _ = R path037 (codeAt 1184) := transition036
    _ = R path038 (codeAt 1216) := transition037
    _ = R path039 (codeAt 1248) := transition038
    _ = R path040 (codeAt 1280) := transition039
    _ = R path041 (codeAt 1312) := transition040
    _ = R path042 (codeAt 1344) := transition041
    _ = R path043 (codeAt 1376) := transition042
    _ = R path044 (codeAt 1408) := transition043
    _ = R path045 (codeAt 1440) := transition044
    _ = R path046 (codeAt 1472) := transition045
    _ = R path047 (codeAt 1504) := transition046
    _ = R path048 (codeAt 1536) := transition047
    _ = R path049 (codeAt 1568) := transition048
    _ = R path050 (codeAt 1600) := transition049
    _ = R path051 (codeAt 1632) := transition050
    _ = R path052 (codeAt 1664) := transition051
    _ = R path053 (codeAt 1696) := transition052
    _ = R path054 (codeAt 1728) := transition053
    _ = R path055 (codeAt 1760) := transition054
    _ = R path056 (codeAt 1792) := transition055
    _ = R path057 (codeAt 1824) := transition056
    _ = R path058 (codeAt 1856) := transition057
    _ = R path059 (codeAt 1888) := transition058
    _ = R path060 (codeAt 1920) := transition059
    _ = R path061 (codeAt 1952) := transition060
    _ = R path062 (codeAt 1984) := transition061
    _ = R path063 (codeAt 2016) := transition062
    _ = R path064 (codeAt 2048) := transition063
    _ = R path065 (codeAt 2080) := transition064
    _ = R path066 (codeAt 2112) := transition065
    _ = R path067 (codeAt 2144) := transition066
    _ = R path068 (codeAt 2176) := transition067
    _ = R path069 (codeAt 2208) := transition068
    _ = R path070 (codeAt 2240) := transition069
    _ = R path071 (codeAt 2272) := transition070
    _ = R path072 (codeAt 2304) := transition071
    _ = R path073 (codeAt 2336) := transition072
    _ = R path074 (codeAt 2368) := transition073
    _ = R path075 (codeAt 2400) := transition074
    _ = R path076 (codeAt 2432) := transition075
    _ = R path077 (codeAt 2464) := transition076
    _ = R path078 (codeAt 2496) := transition077
    _ = R path079 (codeAt 2528) := transition078
    _ = R path080 (codeAt 2560) := transition079
    _ = R path081 (codeAt 2592) := transition080
    _ = R path082 (codeAt 2624) := transition081
    _ = R path083 (codeAt 2656) := transition082
    _ = R path084 (codeAt 2688) := transition083
    _ = R path085 (codeAt 2720) := transition084
    _ = R path086 (codeAt 2752) := transition085
    _ = R path087 (codeAt 2784) := transition086
    _ = R path088 (codeAt 2816) := transition087
    _ = R path089 (codeAt 2848) := transition088
    _ = R path090 (codeAt 2880) := transition089
    _ = R path091 (codeAt 2912) := transition090
    _ = R path092 (codeAt 2944) := transition091
    _ = R path093 (codeAt 2976) := transition092
    _ = R path094 (codeAt 3008) := transition093
    _ = R path095 (codeAt 3040) := transition094
    _ = R path096 (codeAt 3072) := transition095
    _ = R path097 (codeAt 3104) := transition096
    _ = R path098 (codeAt 3136) := transition097
    _ = R path099 (codeAt 3168) := transition098
    _ = R path100 (codeAt 3200) := transition099
    _ = R path101 (codeAt 3232) := transition100
    _ = R path102 (codeAt 3264) := transition101
    _ = R path103 (codeAt 3296) := transition102
    _ = R path104 (codeAt 3328) := transition103
    _ = R path105 (codeAt 3360) := transition104
    _ = R path106 (codeAt 3392) := transition105
    _ = R path107 (codeAt 3424) := transition106
    _ = R path108 (codeAt 3456) := transition107
    _ = R path109 (codeAt 3488) := transition108
    _ = R path110 (codeAt 3520) := transition109
    _ = R path111 (codeAt 3552) := transition110
    _ = R path112 (codeAt 3584) := transition111
    _ = R path113 (codeAt 3616) := transition112
    _ = R path114 (codeAt 3648) := transition113
    _ = R path115 (codeAt 3680) := transition114
    _ = R path116 (codeAt 3712) := transition115
    _ = R path117 (codeAt 3744) := transition116
    _ = R path118 (codeAt 3776) := transition117
    _ = R path119 (codeAt 3808) := transition118
    _ = R path120 (codeAt 3837) := transition119

/-- The chain returns the exact original residual computation with no work
and no certificate code remaining. -/
theorem residual_closed :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 10321 53 cut))
      (makeConfig 10321 53 .sixHoles) [root] initialCode = some 0 :=
  finish_frontier WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (makeConfig 10321 53 .sixHoles) root path000 path120 initialCode
    (codeAt 0) (codeAt 3837) rfl rfl initial_code terminal_code complete_frontier

/-- The unchanged original packed Boolean test, proved from exact segments. -/
theorem accepted : test .sixHoles 10321 cell = true := by
  have result := residual_closed
  unfold cut root initialCode at result
  exact test_of_residual .sixHoles 10321 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive result

/-- The original search tree has no unresolved node. -/
theorem closed : (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 10321 cell accepted

end E1052Session9a73.Row841
