import StandardPaths

namespace TableauFleet

/-- Two integer coordinate systems for the same distinct coarse entries make
the same backward comparison, including at a boundary with a missing cell. -/
theorem backwardChoice_bands_agree
    {ι : Type*} (rank f g : ι → ℤ) (left above : Option ι)
    {M N D E : ℤ} (hm : 2 * D + 1 < M) (hn : 2 * E + 1 < N)
    (hd : 0 ≤ D) (he : 0 ≤ E) (inj : Function.Injective rank)
    (hf : ∀ i, InBand M D (rank i) (f i)) (hg : ∀ i, InBand N E (rank i) (g i)) :
    hcBackwardChoice (left.map f) (above.map f) =
      hcBackwardChoice (left.map g) (above.map g) := by
  cases left with
  | none => cases above <;> rfl
  | some l =>
    cases above with
    | none => rfl
    | some a =>
      by_cases hla : l = a
      · subst a
        simp [hcBackwardChoice, show ¬ f l - 1 > f l by omega,
          show ¬ g l - 1 > g l by omega]
      · exact (npsBackward_both hm hd (hf l) (hf a) (inj.ne hla)).trans
          (npsBackward_both hn he (hg l) (hg a) (inj.ne hla)).symm

def backwardPort (s : Finset Cell) (p : Prop) [Decidable p] (c : Cell) : Option Cell :=
  if p ∧ c ∈ s then some c else none

theorem backwardPort_map (s : Finset Cell) (p : Prop) [Decidable p]
    (f : HCGrid) (c : Cell) :
    (backwardPort s p c).map f = if p then hcRead s f c else none := by
  by_cases hp : p <;> by_cases hc : c ∈ s <;> simp [backwardPort, hcRead, hp, hc]

/-- All candidates trace identical backward paths in the two embeddings.
The same assertion also covers paths that fail to reach the pivot. -/
theorem hcBackPath_bands_agree (s : Finset Cell) (pivot : Cell) (rank f g : HCGrid)
    {M N D E : ℤ} (hm : 2 * D + 1 < M) (hn : 2 * E + 1 < N)
    (hd : 0 ≤ D) (he : 0 ≤ E) (inj : Function.Injective rank)
    (hf : ∀ i, InBand M D (rank i) (f i)) (hg : ∀ i, InBand N E (rank i) (g i))
    (fuel : ℕ) (c : Cell) :
    hcBackPath s f pivot fuel c = hcBackPath s g pivot fuel c := by
  have choice (i : Cell) := backwardChoice_bands_agree rank f g
    (backwardPort s (pivot.2 < i.2) (i.1, i.2 - 1))
    (backwardPort s (0 < i.1) (i.1 - 1, i.2)) hm hn hd he inj hf hg
  simp only [backwardPort_map] at choice
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih => simp only [hcBackPath, choice c, ih]

/-- The hook offsets determine the candidate list and all paths agree, so the
algorithm selects exactly the same winning candidate in either embedding. -/
theorem hcPickPath_bands_agree (s : Finset Cell) (pivot : Cell) (rank f g hook : HCGrid)
    {M N D E : ℤ} (hm : 2 * D + 1 < M) (hn : 2 * E + 1 < N)
    (hd : 0 ≤ D) (he : 0 ≤ E) (inj : Function.Injective rank)
    (hf : ∀ i, InBand M D (rank i) (f i)) (hg : ∀ i, InBand N E (rank i) (g i)) :
    hcPickPath s f hook pivot = hcPickPath s g hook pivot := by
  have eqpath := fun c => hcBackPath_bands_agree s pivot rank f g hm hn hd he inj hf hg
    (s.card + 1) c
  unfold hcPickPath
  simp_rw [eqpath]

/-- The corresponding inverse motion on unadjusted, pairwise distinct labels. -/
def npsUndoPath : List Cell → HCGrid → HCGrid
  | c :: prev :: rest, rank => npsUndoPath (prev :: rest) (swapEntries prev c rank)
  | _, rank => rank

theorem inverseEdge_bands (prev c : Cell) (rank fine : HCGrid) {M D step : ℤ}
    (hs : -1 ≤ step ∧ step ≤ 1) (h : ∀ i, InBand M D (rank i) (fine i)) (i : Cell) :
    InBand M (D + 1) (swapEntries prev c rank i)
      (if i = prev then fine c else if i = c then fine prev - step else fine i) := by
  by_cases hip : i = prev
  · simp only [swapEntries, if_pos hip]
    exact inBand_mono (h c) (by omega)
  by_cases hic : i = c
  · simp only [swapEntries, if_neg hip, if_pos hic]
    simpa only [sub_eq_add_neg] using inBand_add M D (rank prev) (fine prev)
      (-step) 1 (h prev) (by omega)
  · simp only [swapEntries, if_neg hip, if_neg hic]
    exact inBand_mono (h i) (by omega)

theorem npsUndoPath_bands (M : ℤ) :
    ∀ (path : List Cell) (rank fine : HCGrid) (D : ℤ),
      Function.Injective rank → (∀ i, InBand M D (rank i) (fine i)) →
      Function.Injective (npsUndoPath path rank) ∧
      ∀ i, InBand M (D + path.length) (npsUndoPath path rank i) (hcUndoPath path fine i)
  | [], _, _, _, inj, h => by simpa [npsUndoPath, hcUndoPath] using And.intro inj h
  | [_], _, _, _, inj, h => by
      refine ⟨inj, fun i => inBand_mono (h i) ?_⟩
      simp
  | c :: b :: tail, rank, fine, D, inj, h => by
      let δ : ℤ := if b.1 = c.1 then 1 else -1
      let next : HCGrid := fun i => if i = b then fine c else if i = c then fine b - δ else fine i
      have hs : -1 ≤ δ ∧ δ ≤ 1 := by unfold δ; split <;> decide
      have tailResult := npsUndoPath_bands M (b :: tail) (swapEntries b c rank) next (D + 1)
        (swapEntries_injective b c inj) (inverseEdge_bands b c rank fine hs h)
      have radius : D + ((c :: b :: tail).length : ℤ) = (D+1) + ((b :: tail).length : ℤ) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      rw [radius]
      exact tailResult

end TableauFleet
