import lemmas.H3SegmentedF2f3.Adapter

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
