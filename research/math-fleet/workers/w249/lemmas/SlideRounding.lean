import RankPermutations

namespace TableauFleet

open OMA.S_mo_270482

abbrev forwardCost (s : Finset Cell) : ℤ := (hcFuel s : ℤ) * s.card
abbrev backwardCost (s : Finset Cell) : ℤ := ((s.card : ℤ) + 2) * s.card

/-- Agreement inside the shape suffices to identify the underlying labeling. -/
theorem labeling_eq_of_close {s : Finset Cell} {M D E : ℤ}
    (hm : 0 ≤ M) (gap : D + E < M) (L K : Labeling s) (t : HCGrid)
    (hL : ∀ c ∈ s, InBand M D (paddedRank s L c) (t c))
    (hK : ∀ c ∈ s, InBand M E (paddedRank s K c) (t c)) : L = K := by
  apply Equiv.ext
  intro c
  apply Fin.ext
  have hl := hL c.val c.property
  have hk := hK c.val c.property
  simp only [paddedRank, dif_pos c.property, InBand] at hl hk
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have le : (((L c).val : ℤ) + 1) + 1 ≤ ((K c).val : ℤ) + 1 := by omega
    have q := mul_le_mul_of_nonneg_left le hm
    rw [mul_add M (_ + 1) 1, mul_one] at q
    omega
  · have le : (((K c).val : ℤ) + 1) + 1 ≤ ((L c).val : ℤ) + 1 := by omega
    have q := mul_le_mul_of_nonneg_left le hm
    rw [mul_add M (_ + 1) 1, mul_one] at q
    omega

theorem gridPad_bands {s : Finset Cell} (rank t : HCGrid) {M D : ℤ} (hd : 0 ≤ D)
    (h : ∀ c ∈ s, InBand M D (rank c) (t c)) (c : Cell) :
    InBand M D (rank c) (gridPad s (fun i => M * rank i) t c) := by
  by_cases hc : c ∈ s
  · simpa only [gridPad, if_pos hc] using h c hc
  · simp only [gridPad, if_neg hc, InBand]
    omega

theorem forward_signed_bands {shape : YoungDiagram} {k : ℕ} (e : HCTraceEquiv shape k)
    (content : HCSignedContent k shape.cells) (L : Labeling shape.cells) {M D : ℤ}
    (hm : 2 * (D + forwardCost shape.cells) + 1 < M) (hd : 0 ≤ D)
    (h : ∀ i ∈ shape.cells, InBand M D (paddedRank shape.cells L i) (hcContentGrid content i)) :
    ∃ K : Labeling shape.cells,
      npsForward shape.cells (paddedRank shape.cells L) =
        (paddedRank shape.cells K, hcHookGrid (e.equiv content).2) ∧
      ∀ i ∈ shape.cells, InBand M (D + forwardCost shape.cells) (paddedRank shape.cells K i)
        (hcTableauGrid (e.equiv content).1 i) := by
  let s := shape.cells
  let r := paddedRank s L
  let pad := fun i => M * r i
  let t := hcContentGrid content
  have fine : hcForward s (gridPad s pad t) =
      gridPadState s pad (hcTableauGrid (e.equiv content).1, hcHookGrid (e.equiv content).2) := by
    rw [hcForward_gridPad, e.forward]
  obtain ⟨hooks, _, bands⟩ := npsForward_bands s r (gridPad s pad t) hm hd
    (paddedRank_injective s L) (gridPad_bands r t hd h)
  rw [fine] at hooks bands
  obtain ⟨K, hK⟩ := npsForward_packed s r ⟨L,rfl⟩
  refine ⟨K, Prod.ext hK.symm hooks, fun i hi => ?_⟩
  simpa only [← hK, gridPadState, gridPad, if_pos hi] using bands i

theorem backward_signed_bands {shape : YoungDiagram} {k : ℕ} (e : HCTraceEquiv shape k)
    (T : HCTableau shape k) (H : HCSignedHook shape.cells) (K : Labeling shape.cells)
    {M D : ℤ} (hm : 2 * (D + backwardCost shape.cells) + 1 < M) (hd : 0 ≤ D)
    (h : ∀ i ∈ shape.cells, InBand M D (paddedRank shape.cells K i) (hcTableauGrid T i)) :
    ∃ L : Labeling shape.cells,
      npsBackward shape.cells (paddedRank shape.cells K) (hcHookGrid H) =
        some (paddedRank shape.cells L, fun _ => 0) ∧
      ∀ i ∈ shape.cells, InBand M (D + backwardCost shape.cells) (paddedRank shape.cells L i)
        (hcContentGrid (e.equiv.symm (T,H)) i) := by
  let s := shape.cells
  let r := paddedRank s K
  let pad := fun i => M * r i
  let content := hcContentGrid (e.equiv.symm (T,H))
  have ok : hcBackward s (gridPad s pad (hcTableauGrid T)) (hcHookGrid H) =
      some (gridPad s pad content, fun _ => 0) := by
    rw [hcBackward_gridPad, e.backward]
    rfl
  obtain ⟨q,hq,_,bands⟩ := npsBackward_bands s r _ _ _ hm hd
    (paddedRank_injective s K) (gridPad_bands r _ hd h) ok
  obtain ⟨L,hL⟩ := npsExtract_fold_packed s (hcColumnOrder s) (r,hcHookGrid H)
    (q,fun _ => 0) ⟨K,rfl⟩ hq
  refine ⟨L, ?_, fun i hi => ?_⟩
  · simpa only [hL] using hq
  · simpa only [hL, gridPad, if_pos hi, content] using bands i

end TableauFleet
