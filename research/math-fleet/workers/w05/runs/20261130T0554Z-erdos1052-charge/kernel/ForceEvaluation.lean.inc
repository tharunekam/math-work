/-- Force a concrete natural before passing it to the continuation. The rebuilt
successor contains the predecessor from kernel reduction of the major premise. -/
private def forceChargeNat {α : Type u} (n : ℕ) (next : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (next 0) (fun p => next (Nat.succ p))

private theorem forceChargeNat_eq {α : Type u} (n : ℕ) (next : ℕ → α) :
    forceChargeNat n next = next n := by
  cases n <;> rfl

/-- Rebuild the spine and each entry before any consumer inspects the list. -/
private def forceChargeList {α : Type u} (xs : List ℕ) (next : List ℕ → α) : α :=
  List.rec (motive := fun _ => (List ℕ → α) → α)
    (fun done => done [])
    (fun x _ rest done => forceChargeNat x fun ready => rest fun tail => done (ready :: tail))
    xs next

private theorem forceChargeList_eq {α : Type u} (xs : List ℕ) (next : List ℕ → α) :
    forceChargeList xs next = next xs := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih =>
    change (forceChargeNat x fun ready =>
      forceChargeList xs fun tail => next (ready :: tail)) = next (x :: xs)
    rw [forceChargeNat_eq, ih]

/-- Materialize only quantities used after decoding. The continuation receives
the common denominator directly, so paying a subset cannot reopen the precision
or multiply the budget denominator a second time. -/
private def withChargeValues {α : Type u} (d : CompactChargeRow)
    (use : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → α) : α :=
  forceChargeNat d.z fun z =>
  forceChargeNat d.H fun H =>
  forceChargeNat d.e fun e =>
  forceChargeNat d.budgetNum fun B =>
  forceChargeNat d.denominator fun denominator =>
  forceChargeList d.amounts fun amounts =>
  forceChargeNat d.nextOffset fun offset =>
  use z H e B denominator amounts offset

private theorem withChargeValues_eq {α : Type u} (d : CompactChargeRow)
    (use : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → α) :
    withChargeValues d use = use d.z d.H d.e d.budgetNum d.denominator d.amounts d.nextOffset := by
  simp only [withChargeValues,forceChargeNat_eq,forceChargeList_eq]

/-- Strict version of the already certified natural-arithmetic replay step.
The direct case needs neither a tape read nor a materialized list of factors. -/
private def replayChargeStepForced (previous : ChargeEval) : ChargeEval := fun b D X cursor =>
  if 2 * scale X ≤ D then some cursor else
    forceChargeList (X.sort (· ≤ ·)) fun ascending =>
    forceChargeList ascending.reverse fun descending =>
    withChargeValues (decodeChargeRow cursor b D ascending) fun z H e B denominator amounts offset =>
      let units := fun f => (amounts[ascending.idxOf f]?).getD 0
      let row : Row := ⟨z, H, e, fun f => unitCost B denominator (units f)⟩
      if checkLocalNat b D descending row compositeDivisor B denominator units &&
          mersenneCutCheck e z then
        replayChargeChildren previous b D X z descending offset
      else none

private theorem replayChargeStepForced_eq (previous : ChargeEval) :
    replayChargeStepForced previous = replayChargeStep previous := by
  funext b D X cursor
  unfold replayChargeStepForced replayChargeStep
  by_cases direct : 2 * scale X ≤ D
  · simp only [if_pos direct]
  · simp only [if_neg direct,forceChargeList_eq,withChargeValues_eq,
      CompactChargeRow.asRow,CompactChargeRow.units]
    rfl

private def replayChargeForced : ℕ → ChargeEval :=
  Nat.rec (motive := fun _ => ChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeStepForced previous)

private theorem replayChargeForced_eq (depth : ℕ) : replayChargeForced depth = replayCharge depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    change replayChargeStepForced (replayChargeForced depth) = replayChargeStep (replayCharge depth)
    rw [ih,replayChargeStepForced_eq]

private theorem replayChargeForced_sound (l b D : ℕ) (X : Finset ℕ) (i j : ℕ)
    (run : replayChargeForced l b D X i = some j) : Supported l b D X :=
  replayCharge_sound l b D X i j (by simpa only [replayChargeForced_eq] using run)

