import ForwardPadding
import HookContentSelectedPath
import StandardBackward

namespace TableauFleet

theorem hcBackPath_gridPad (s : Finset Cell) (outside t : HCGrid) (pivot : Cell)
    (fuel : ℕ) (c : Cell) :
    hcBackPath s (gridPad s outside t) pivot fuel c = hcBackPath s t pivot fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih => simp only [hcBackPath, hcRead_gridPad, ih]

theorem hcPickPath_gridPad (s : Finset Cell) (outside t hook : HCGrid) (pivot : Cell) :
    hcPickPath s (gridPad s outside t) hook pivot = hcPickPath s t hook pivot := by
  unfold hcPickPath
  simp_rw [hcBackPath_gridPad]

def undoEdge (a b : Cell) (d : ℤ) (f : HCGrid) (x : Cell) :=
  if x = a then f b else if x = b then f a - d else f x

theorem undoEdge_gridPad (s : Finset Cell) (outside t : HCGrid) (a b : Cell)
    (ha : a ∈ s) (hb : b ∈ s) (d : ℤ) :
    undoEdge a b d (gridPad s outside t) = gridPad s outside (undoEdge a b d t) := by
  funext i
  by_cases hi : i ∈ s
  · simp [gridPad, undoEdge, hi, ha, hb]
  · have hia : i ≠ a := fun he => hi (he ▸ ha)
    have hib : i ≠ b := fun he => hi (he ▸ hb)
    simp [gridPad, undoEdge, hi, hia, hib]

theorem hcUndoPath_gridPad (s : Finset Cell) (outside : HCGrid) :
    ∀ (path : List Cell) (t : HCGrid), (∀ i ∈ path, i ∈ s) →
      hcUndoPath path (gridPad s outside t) = gridPad s outside (hcUndoPath path t)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: b :: tail, t, hp => by
      let d : ℤ := if b.1 = c.1 then 1 else -1
      change hcUndoPath (b :: tail) (undoEdge b c d (gridPad s outside t)) =
        gridPad s outside (hcUndoPath (b :: tail) (undoEdge b c d t))
      rw [undoEdge_gridPad s outside t b c (hp b (by simp)) (hp c (by simp))]
      exact hcUndoPath_gridPad s outside (b :: tail) _ (fun i hi => hp i (List.mem_cons_of_mem _ hi))

theorem hcExtract_gridPad (s : Finset Cell) (outside : HCGrid) (st : HCGrid × HCGrid)
    (c : Cell) :
    hcExtract s (gridPadState s outside st) c = (hcExtract s st c).map (gridPadState s outside) := by
  rcases st with ⟨t, hook⟩
  cases hp : hcPickPath s t hook c with
  | none => simp [hcExtract, gridPadState, hcPickPath_gridPad, hp]
  | some p =>
    have hs := (hcPickPath_supported s t hook c p hp).1
    cases hhead : p.head? with
    | none => simp [hcExtract, gridPadState, hcPickPath_gridPad, hp, hhead]
    | some a => simp [hcExtract, gridPadState, hcPickPath_gridPad, hp, hhead,
        hcUndoPath_gridPad s outside p t hs]

theorem hcExtract_fold_gridPad (s : Finset Cell) (outside : HCGrid)
    (pivots : List Cell) (st : HCGrid × HCGrid) :
    pivots.foldlM (hcExtract s) (gridPadState s outside st) =
      (pivots.foldlM (hcExtract s) st).map (gridPadState s outside) := by
  induction pivots generalizing st with
  | nil => rfl
  | cons p ps ih =>
    cases hh : hcExtract s st p with
    | none => simp [List.foldlM, hcExtract_gridPad, hh]
    | some u => simpa [List.foldlM, hcExtract_gridPad, hh] using ih u

theorem hcBackward_gridPad (s : Finset Cell) (outside t hook : HCGrid) :
    hcBackward s (gridPad s outside t) hook =
      (hcBackward s t hook).map (gridPadState s outside) :=
  hcExtract_fold_gridPad s outside (hcColumnOrder s) (t,hook)

/-- A successful full fine inverse determines an ordinary inverse with the
same final hook grid, with maximal fine error p(p+2). -/
theorem npsBackward_bands (s : Finset Cell) (rank fine hook : HCGrid) (out : HCGrid × HCGrid)
    {M D : ℤ} (hm : 2 * (D + ((s.card : ℤ) + 2) * s.card) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rank) (hb : ∀ i, InBand M D (rank i) (fine i))
    (ok : hcBackward s fine hook = some out) :
    ∃ r : HCGrid, npsBackward s rank hook = some (r,out.2) ∧ Function.Injective r ∧
      ∀ i, InBand M (D + ((s.card : ℤ) + 2) * s.card) (r i) (out.1 i) := by
  have hm' : 2 * (D + ((s.card + 2 : ℕ) : ℤ) * ((hcColumnOrder s).length : ℤ)) + 1 < M := by
    simpa [hcColumnOrder_length] using hm
  simpa [npsBackward, hcColumnOrder_length] using
    npsExtract_fold_bands s (hcColumnOrder s) (s.card + 2)
      (fun f h c p hp => (hcPickPath_supported s f h c p hp).2) rank fine hook out hm' hd hi hb ok

end TableauFleet
