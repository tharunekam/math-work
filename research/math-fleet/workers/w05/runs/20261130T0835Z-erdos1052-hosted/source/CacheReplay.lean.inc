/-- A stored entry contains a proof for the complete mathematical state. The
offsets describe where that state's proof stops in this particular tape. -/
private structure ChargeAnchor where
  depth : ℕ
  b : ℕ
  D : ℕ
  factors : List ℕ
  start : ℕ
  finish : ℕ
  checked : Supported depth b D factors.toFinset

private inductive ChargeAnchorTree where
  | empty
  | node (entry : ChargeAnchor) (left right : ChargeAnchorTree)

/-- Searching a tree of entries requires an exact cursor match followed by
equality of all four mathematical state fields. A malformed tree can miss
an entry, but a matching entry carries its own proof. -/
private def lookupChargeAnchor (depth b D : ℕ) (fs : List ℕ) (i : ℕ) :
    ChargeAnchorTree → Option ℕ
  | .empty => none
  | .node entry left right =>
    if i < entry.start then lookupChargeAnchor depth b D fs i left else
    if entry.start < i then lookupChargeAnchor depth b D fs i right else
    if depth = entry.depth ∧ b = entry.b ∧ D = entry.D ∧ fs = entry.factors then
      some entry.finish
    else none

private theorem lookupChargeAnchor_entry (depth b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (tree : ChargeAnchorTree) : lookupChargeAnchor depth b D fs i tree = some j →
    ∃ entry : ChargeAnchor, entry.start = i ∧ entry.finish = j ∧
      entry.depth = depth ∧ entry.b = b ∧ entry.D = D ∧ entry.factors = fs := by
  induction tree with
  | empty =>
    intro hit
    change (none : Option ℕ) = some j at hit
    cases hit
  | node entry left right ihLeft ihRight =>
    intro hit
    by_cases before : i < entry.start
    · apply ihLeft
      simpa only [lookupChargeAnchor, if_pos before] using hit
    by_cases after : entry.start < i
    · apply ihRight
      simpa only [lookupChargeAnchor, if_neg before, if_pos after] using hit
    by_cases sameState : depth = entry.depth ∧ b = entry.b ∧ D = entry.D ∧ fs = entry.factors
    · have endEq : some entry.finish = some j := by
        simpa only [lookupChargeAnchor, if_neg before, if_neg after, if_pos sameState] using hit
      obtain ⟨dl, db, dD, dfs⟩ := sameState
      exact ⟨entry, by omega, Option.some.inj endEq, dl.symm, db.symm, dD.symm, dfs.symm⟩
    · have impossible : (none : Option ℕ) = some j := by
        simpa only [lookupChargeAnchor, if_neg before, if_neg after, if_neg sameState] using hit
      cases impossible

private theorem lookupChargeAnchor_sound (depth b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (tree : ChargeAnchorTree) (hit : lookupChargeAnchor depth b D fs i tree = some j) :
    Supported depth b D fs.toFinset := by
  obtain ⟨entry, _, _, dl, db, dD, dfs⟩ := lookupChargeAnchor_entry depth b D fs i j tree hit
  simpa only [dl, db, dD, dfs] using entry.checked

/-- The list evaluator's step accepts any continuation that proves its child
obligations. This is the same direct/charge proof as the uncached traversal. -/
private theorem replayChargeListContinuation_sound (l : ℕ) (previous : ListChargeEval)
    (ih : ∀ b D fs i j, previous b D fs i = some j → Supported l b D fs.toFinset)
    (b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (run : replayChargeListStepForced previous b D fs i = some j) :
    Supported (l+1) b D fs.toFinset := by
  rw [replayChargeListStepForced_eq] at run
  by_cases direct : 2 * scale fs.toFinset ≤ D
  · exact Supported.direct direct
  · let descending := fs.reverse
    let d := decodeChargeRow i b D fs
    let row := d.asRow fs
    have fs_eq : descending.toFinset = fs.toFinset := by
      simp [descending]
    have step :
        (if checkLocalNat b D descending row compositeDivisor
            d.budgetNum d.denominator (d.units fs) && mersenneCutCheck d.e d.z then
          replayChargeListChildren previous b D fs d.z descending d.nextOffset
        else none) = some j := by
      simpa only [replayChargeListStep, if_neg direct] using run
    cases checked : checkLocalNat b D descending row compositeDivisor
        d.budgetNum d.denominator (d.units fs) && mersenneCutCheck d.e d.z with
    | false =>
      have impossible : (none : Option ℕ) = some j := by
        simpa only [checked, Bool.false_eq_true, if_false] using step
      cases impossible
    | true =>
      have checks : checkLocalNat b D descending row compositeDivisor
          d.budgetNum d.denominator (d.units fs) = true ∧
          mersenneCutCheck d.e d.z = true := by
        simpa only [Bool.and_eq_true] using checked
      obtain ⟨localOK, mersOK⟩ := checks
      have childrenRun : scanChildren b row.z row.z descending
          (replayChargeListChild previous D fs) d.nextOffset = some j := by
        change scanChildren b d.z d.z descending
          (replayChargeListChild previous D fs) d.nextOffset = some j
        rw [if_pos checked] at step
        exact step
      have childOK : ∀ k U a c,
          replayChargeListChild previous D fs k U a = some c →
          let y := value k 0 U
          Composite y (compositeDivisor y) ∨
            Supported l y (D*2^k) (insert y (descending.toFinset \ U)) := by
        intro k U a c h
        dsimp only
        by_cases hc : excludedComposite (value k 0 U) = true
        · exact Or.inl (excludedComposite_composite hc)
        · have childRun : previous (value k 0 U) (D*2^k)
              (replayChildFactors fs U (value k 0 U)) a = some c := by
            simpa only [replayChargeListChild, forceChargeNat_eq, if_neg hc] using h
          exact Or.inr (by
            simpa only [fs_eq, replayChildFactors_set] using ih _ _ _ _ _ childRun)
      have supported := chargeOfPrunedTree (l := l) row compositeDivisor rfl
        (checkLocalNat_to_pruned localOK) (mersenneCutCheck_sound mersOK)
        (replayChargeListChild previous D fs) childOK childrenRun
      simpa only [fs_eq] using supported

/-- A stored proof may replace a charged subtree. A direct state always returns
its incoming cursor, even when the table contains an entry for that state. -/
private def replayCachedChargeStep (tree : ChargeAnchorTree) (depth : ℕ)
    (previous : ListChargeEval) : ListChargeEval := fun b D fs i =>
  match lookupChargeAnchor depth b D fs i tree with
  | none => replayChargeListStepForced previous b D fs i
  | some finish => if 2 * scale fs.toFinset ≤ D then some i else some finish

private theorem replayCachedChargeStep_direct (tree : ChargeAnchorTree) (depth : ℕ)
    (previous : ListChargeEval) (b D : ℕ) (fs : List ℕ) (i : ℕ)
    (direct : 2 * scale fs.toFinset ≤ D) :
    replayCachedChargeStep tree depth previous b D fs i = some i := by
  unfold replayCachedChargeStep
  cases lookupChargeAnchor depth b D fs i tree with
  | none => simp only [replayChargeListStepForced, if_pos direct]
  | some finish => simp only [if_pos direct]

private def replayWithCache (tree : ChargeAnchorTree) : ℕ → ListChargeEval :=
  Nat.rec (motive := fun _ => ListChargeEval) (fun _ _ _ _ => none)
    (fun l previous => replayCachedChargeStep tree (l+1) previous)

private theorem replayWithCache_empty (l : ℕ) :
    replayWithCache .empty l = replayChargeListForced l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    funext b D fs i
    change replayChargeListStepForced (replayWithCache .empty l) b D fs i =
      replayChargeListStepForced (replayChargeListForced l) b D fs i
    rw [ih]

private theorem replayWithCache_sound (tree : ChargeAnchorTree) (l : ℕ) :
    ∀ b D fs i j, replayWithCache tree l b D fs i = some j → Supported l b D fs.toFinset := by
  induction l with
  | zero =>
    intro b D fs i j run
    change (none : Option ℕ) = some j at run
    cases run
  | succ l ih =>
    intro b D fs i j run
    change replayCachedChargeStep tree (l+1) (replayWithCache tree l) b D fs i = some j at run
    cases cached : lookupChargeAnchor (l+1) b D fs i tree with
    | none =>
      apply replayChargeListContinuation_sound l (replayWithCache tree l) ih b D fs i j
      simpa only [replayCachedChargeStep, cached] using run
    | some finish =>
      exact lookupChargeAnchor_sound (l+1) b D fs i finish tree cached

#print axioms lookupChargeAnchor_entry
#print axioms lookupChargeAnchor_sound
#print axioms replayChargeListContinuation_sound
#print axioms replayCachedChargeStep_direct
#print axioms replayWithCache_empty
#print axioms replayWithCache_sound
