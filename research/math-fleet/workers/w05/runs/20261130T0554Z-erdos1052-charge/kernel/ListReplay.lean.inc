private abbrev ListChargeEval := ℕ → ℕ → List ℕ → ℕ → Option ℕ

/-- The successor discards the consumed factors and adjoins its new factor.
During replay the new factor is larger than all old ones, so appending it also
preserves the order used to encode the amounts. Only the set identity below
is needed for soundness. -/
private def replayChildFactors (fs : List ℕ) (U : Finset ℕ) (y : ℕ) : List ℕ :=
  (fs.filter fun f => decide (f ∉ U)) ++ [y]

private theorem replayChildFactors_set (fs : List ℕ) (U : Finset ℕ) (y : ℕ) :
    (replayChildFactors fs U y).toFinset = insert y (fs.toFinset \ U) := by
  ext f
  simp [replayChildFactors, or_comm]

private def replayChargeListChild (previous : ListChargeEval) (D : ℕ) (fs : List ℕ)
    (k : ℕ) (U : Finset ℕ) (cursor : ℕ) : Option ℕ :=
  let y := value k 0 U
  if excludedComposite y = true then some cursor
  else previous y (D*2^k) (replayChildFactors fs U y) cursor

private def replayChargeListChildren (previous : ListChargeEval) (b D : ℕ) (fs : List ℕ)
    (z : ℕ) (descending : List ℕ) (cursor : ℕ) : Option ℕ :=
  scanChildren b z z descending (replayChargeListChild previous D fs) cursor

private def replayChargeListStep (previous : ListChargeEval) : ListChargeEval := fun b D fs cursor =>
  if 2 * scale fs.toFinset ≤ D then some cursor else
    let descending := fs.reverse
    let d := decodeChargeRow cursor b D fs
    let row := d.asRow fs
    let checked := checkLocalNat b D descending row compositeDivisor
      d.budgetNum d.denominator (d.units fs)
    if checked && mersenneCutCheck d.e d.z then
      replayChargeListChildren previous b D fs d.z descending d.nextOffset
    else none

private def replayChargeList : ℕ → ListChargeEval :=
  Nat.rec (motive := fun _ => ListChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeListStep previous)

private theorem replayChargeList_sound (l : ℕ) :
    ∀ b D fs i j, replayChargeList l b D fs i = some j → Supported l b D fs.toFinset := by
  induction l with
  | zero =>
    intro b D fs i j run
    simp [replayChargeList] at run
  | succ l ih =>
    intro b D fs i j run
    change replayChargeListStep (replayChargeList l) b D fs i = some j at run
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
            replayChargeListChildren (replayChargeList l) b D fs d.z descending d.nextOffset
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
            (replayChargeListChild (replayChargeList l) D fs) d.nextOffset = some j := by
          change scanChildren b d.z d.z descending
            (replayChargeListChild (replayChargeList l) D fs) d.nextOffset = some j
          rw [if_pos checked] at step
          exact step
        have childOK : ∀ k U a c,
            replayChargeListChild (replayChargeList l) D fs k U a = some c →
            let y := value k 0 U
            Composite y (compositeDivisor y) ∨
              Supported l y (D*2^k) (insert y (descending.toFinset \ U)) := by
          intro k U a c h
          dsimp only
          by_cases hc : excludedComposite (value k 0 U) = true
          · exact Or.inl (excludedComposite_composite hc)
          · have previous : replayChargeList l (value k 0 U) (D*2^k)
                (replayChildFactors fs U (value k 0 U)) a = some c := by
              simpa only [replayChargeListChild, if_neg hc] using h
            exact Or.inr (by
              simpa only [fs_eq, replayChildFactors_set] using ih _ _ _ _ _ previous)
        have supported := chargeOfPrunedTree (l := l) row compositeDivisor rfl
          (checkLocalNat_to_pruned localOK) (mersenneCutCheck_sound mersOK)
          (replayChargeListChild (replayChargeList l) D fs) childOK childrenRun
        simpa only [fs_eq] using supported

private def replayChargeListStepForced (previous : ListChargeEval) : ListChargeEval := fun b D fs cursor =>
  if 2 * scale fs.toFinset ≤ D then some cursor else
    forceChargeList fs fun ascending =>
    forceChargeList ascending.reverse fun descending =>
    withChargeValues (decodeChargeRow cursor b D ascending) fun z H e B denominator amounts offset =>
      let units := fun f => (amounts[ascending.idxOf f]?).getD 0
      let row : Row := ⟨z, H, e, fun f => unitCost B denominator (units f)⟩
      if checkLocalNat b D descending row compositeDivisor B denominator units &&
          mersenneCutCheck e z then
        replayChargeListChildren previous b D ascending z descending offset
      else none

private theorem replayChargeListStepForced_eq (previous : ListChargeEval) :
    replayChargeListStepForced previous = replayChargeListStep previous := by
  funext b D fs cursor
  unfold replayChargeListStepForced replayChargeListStep
  by_cases direct : 2 * scale fs.toFinset ≤ D
  · simp only [if_pos direct]
  · simp only [if_neg direct, forceChargeList_eq, withChargeValues_eq,
      CompactChargeRow.asRow, CompactChargeRow.units]
    rfl

private def replayChargeListForced : ℕ → ListChargeEval :=
  Nat.rec (motive := fun _ => ListChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeListStepForced previous)

private theorem replayChargeListForced_eq (depth : ℕ) :
    replayChargeListForced depth = replayChargeList depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    change replayChargeListStepForced (replayChargeListForced depth) = replayChargeListStep (replayChargeList depth)
    rw [ih, replayChargeListStepForced_eq]

private theorem replayChargeListForced_sound (l b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (run : replayChargeListForced l b D fs i = some j) : Supported l b D fs.toFinset :=
  replayChargeList_sound l b D fs i j (by simpa only [replayChargeListForced_eq] using run)
