import StandardForward

namespace TableauFleet

def scaledRank (r : HCGrid) : HCGrid := fun i => 3 * r i

theorem scaledRank_bands (r : HCGrid) (i : Cell) :
    InBand 3 0 (r i) (scaledRank r i) := by simp [InBand, scaledRank]

/-- Backwards ordinary jeu de taquin uses the same candidate paths as any
sufficiently separated embedding. A constant spacing three implements the
strict coarse comparisons with the bounded algorithm's integer tie breaker. -/
def npsExtract (s : Finset Cell) (state : HCGrid × HCGrid) (pivot : Cell) :
    Option (HCGrid × HCGrid) := do
  let path ← hcPickPath s (scaledRank state.1) state.2 pivot
  let last ← path.head?
  return (npsUndoPath path state.1, fun c => if c.2 = pivot.2 then
      hcUnrecord pivot.1 last.1 (fun i => state.2 (i, pivot.2)) c.1 else state.2 c)

def npsBackward (s : Finset Cell) (rank hook : HCGrid) :=
  (hcColumnOrder s).foldlM (npsExtract s) (rank, hook)

theorem npsExtract_bands (s : Finset Cell) (pivot : Cell)
    (rank fine hook : HCGrid) (out : HCGrid × HCGrid) (bound : ℕ)
    {M D : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D) (hinj : Function.Injective rank)
    (hb : ∀ i, InBand M D (rank i) (fine i))
    (lengths : ∀ path, hcPickPath s fine hook pivot = some path → path.length ≤ bound)
    (ok : hcExtract s (fine, hook) pivot = some out) :
    ∃ r : HCGrid, npsExtract s (rank, hook) pivot = some (r, out.2) ∧
      Function.Injective r ∧ ∀ i, InBand M (D + bound) (r i) (out.1 i) := by
  have same := hcPickPath_bands_agree s pivot rank (scaledRank rank) fine hook
    (by decide : 2 * (0 : ℤ) + 1 < 3) hm (by decide) hd hinj (scaledRank_bands rank) hb
  cases hpick : hcPickPath s fine hook pivot with
  | none => simp [hcExtract, hpick] at ok
  | some path =>
    cases hhead : path.head? with
    | none => simp [hcExtract, hpick, hhead] at ok
    | some last =>
      obtain ⟨hi, hr⟩ := npsUndoPath_bands M path rank fine D hinj hb
      have hl := lengths path hpick
      have outEq : (hcUndoPath path fine, fun c : Cell => if c.2 = pivot.2 then
          hcUnrecord pivot.1 last.1 (fun i => hook (i, pivot.2)) c.1 else hook c) = out := by
        simpa [hcExtract, hpick, hhead] using ok
      subst out
      exact ⟨npsUndoPath path rank, by simp [npsExtract, same, hpick, hhead], hi,
        fun i => inBand_mono (hr i) (by omega)⟩

/-- The result of the full inverse fine scan can be rounded to the ordinary
inverse scan. Every coarse step uses the genuine hook array and the same
winning candidate. -/
theorem npsExtract_fold_bands (s : Finset Cell) (pivots : List Cell) (bound : ℕ)
    (lengths : ∀ (f h : HCGrid) (c : Cell) path,
      hcPickPath s f h c = some path → path.length ≤ bound)
    (rank fine hook : HCGrid) (out : HCGrid × HCGrid) {M D : ℤ}
    (hm : 2 * (D + (bound : ℤ) * (pivots.length : ℤ)) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rank) (hb : ∀ i, InBand M D (rank i) (fine i))
    (ok : pivots.foldlM (hcExtract s) (fine, hook) = some out) :
    ∃ r : HCGrid, pivots.foldlM (npsExtract s) (rank, hook) = some (r, out.2) ∧
      Function.Injective r ∧ ∀ i, InBand M (D + (bound : ℤ) * (pivots.length : ℤ)) (r i) (out.1 i) := by
  induction pivots generalizing rank fine hook D with
  | nil =>
    have he : (fine, hook) = out := Option.some.inj ok
    subst out
    exact ⟨rank, rfl, hi, by simpa using hb⟩
  | cons c cs ih =>
    have arith : D + (bound : ℤ) * ((c :: cs).length : ℤ) =
        D + (bound : ℤ) + (bound : ℤ) * (cs.length : ℤ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      ring
    have hz : 0 ≤ (bound : ℤ) * (cs.length : ℤ) := by positivity
    have hc : 2 * D + 1 < M := by rw [arith] at hm; omega
    cases step : hcExtract s (fine,hook) c with
    | none => simp [List.foldlM, step] at ok
    | some next =>
      obtain ⟨r, hstep, hInjective, hBands⟩ := npsExtract_bands s c rank fine hook next
        bound hc hd hi hb (lengths fine hook c) step
      have tailOk : cs.foldlM (hcExtract s) (next.1,next.2) = some out := by
        simpa [List.foldlM, step] using ok
      obtain ⟨last, hlast, hlastInj, hlastBands⟩ := ih r next.1 next.2
        (D := D + (bound : ℤ)) (arith ▸ hm) (by positivity) hInjective hBands tailOk
      refine ⟨last, ?_, hlastInj, ?_⟩
      · simpa [List.foldlM, hstep] using hlast
      · rw [arith]
        exact hlastBands

end TableauFleet
