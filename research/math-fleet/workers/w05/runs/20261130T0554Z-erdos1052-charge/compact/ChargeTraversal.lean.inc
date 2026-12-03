private abbrev ChargeEval := ℕ → ℕ → Finset ℕ → ℕ → Option ℕ

private def CompactChargeRow.asRow (d : CompactChargeRow) (ascending : List ℕ) : Row :=
  ⟨d.z, d.H, d.e, fun f => unitCost d.budgetNum d.denominator (d.units ascending f)⟩

/-- The range scan has established that the cut bounds hold. A certified
    composite consumes no row. The previous depth handles every other
    successor, including direct states that also consume no row. -/
private def replayChargeChild (previous : ChargeEval) (D : ℕ) (X : Finset ℕ)
    (k : ℕ) (U : Finset ℕ) (cursor : ℕ) : Option ℕ :=
  let y := value k 0 U
  if excludedComposite y = true then some cursor
  else previous y (D*2^k) (insert y (X \ U)) cursor

private def replayChargeChildren (previous : ChargeEval) (b D : ℕ) (X : Finset ℕ)
    (z : ℕ) (descending : List ℕ) (cursor : ℕ) : Option ℕ :=
  scanChildren b z z descending (replayChargeChild previous D X) cursor

private def replayChargeStep (previous : ChargeEval) : ChargeEval := fun b D X cursor =>
  if 2 * scale X ≤ D then some cursor else
    let ascending := X.sort (· ≤ ·)
    let descending := ascending.reverse
    let d := decodeChargeRow cursor b D ascending
    let row := d.asRow ascending
    let checked := checkLocalPruned b D descending row compositeDivisor
      d.budgetNum d.denominator (d.units ascending)
    if checked && mersenneCutCheck d.e d.z then
      replayChargeChildren previous b D X d.z descending d.nextOffset
    else none

/-- A well-formed charged row descends exactly one unit of mathematical depth. -/
private def replayCharge : ℕ → ChargeEval :=
  Nat.rec (motive := fun _ => ChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeStep previous)
