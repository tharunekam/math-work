import HookContentAlgorithm
import StandardMoves

namespace TableauFleet

theorem inBand_mono {M D E a x : ℤ} (h : InBand M D a x) (hDE : D ≤ E) :
    InBand M E a x := by
  unfold InBand at *
  omega

theorem swapEntries_injective {ι : Type*} [DecidableEq ι] (a b : ι)
    {f : ι → ℤ} (hf : Function.Injective f) :
    Function.Injective (swapEntries a b f) := by
  have eq (i : ι) : swapEntries a b f i = f (Equiv.swap a b i) := by
    by_cases hia : i = a
    · subst i
      simp [swapEntries]
    by_cases hib : i = b
    · subst i
      simp [swapEntries, hia]
    · simp [swapEntries, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
  intro i j hij
  rw [eq, eq] at hij
  exact (Equiv.swap a b).injective (hf hij)

theorem hcForwardChoice_coarse (s : Finset Cell) (c : Cell) (rank fine : HCGrid)
    {M D : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D) (inj : Function.Injective rank)
    (h : ∀ i, InBand M D (rank i) (fine i)) :
    hcForwardChoice (fine c) (hcRead s fine (hcRight c)) (hcRead s fine (hcDown c)) =
      npsForwardChoice (rank c) (hcRead s rank (hcRight c)) (hcRead s rank (hcDown c)) := by
  have hrd : hcRight c ≠ hcDown c := by
    intro he
    have hr := congrArg Prod.fst he
    change c.1 = c.1 + 1 at hr
    omega
  by_cases hr : hcRight c ∈ s <;> by_cases hd' : hcDown c ∈ s
  · simpa only [hcRead, if_pos hr, if_pos hd'] using
      npsForward_both hm hd (h c) (h (hcRight c)) (h (hcDown c))
        (inj.ne (hc_ne_right c)) (inj.ne (hc_ne_down c)) (inj.ne hrd)
  · simpa only [hcRead, if_pos hr, if_neg hd'] using
      npsForward_horiz hm hd (h c) (h (hcRight c)) (inj.ne (hc_ne_right c))
  · simpa only [hcRead, if_neg hr, if_pos hd'] using
      npsForward_vert hm hd (h c) (h (hcDown c)) (inj.ne (hc_ne_down c))
  · simp [hcRead, hr, hd', hcForwardChoice, npsForwardChoice]

def npsForwardWalk (s : Finset Cell) : ℕ → HCGrid → Cell → HCGrid × Cell
  | 0, rank, c => (rank, c)
  | fuel+1, rank, c =>
      match npsForwardChoice (rank c) (hcRead s rank (hcRight c)) (hcRead s rank (hcDown c)) with
      | .stop => (rank, c)
      | .right => npsForwardWalk s fuel (swapEntries c (hcRight c) rank) (hcRight c)
      | .down => npsForwardWalk s fuel (swapEntries c (hcDown c) rank) (hcDown c)

/-- The ordinary and hook-content forward paths end at the same cell. Every
integer entry stays within one additional unit of its coarse band per edge. -/
theorem npsForwardWalk_bands (s : Finset Cell) (fuel : ℕ) (c : Cell)
    (rank fine : HCGrid) {M D : ℤ} (hM : 2 * (D + fuel) + 1 < M) (hD : 0 ≤ D)
    (hi : Function.Injective rank) (h : ∀ i, InBand M D (rank i) (fine i)) :
    (hcForwardWalk s fuel fine c).2 = (npsForwardWalk s fuel rank c).2 ∧
    Function.Injective (npsForwardWalk s fuel rank c).1 ∧
    ∀ i, InBand M (D + fuel) ((npsForwardWalk s fuel rank c).1 i)
      ((hcForwardWalk s fuel fine c).1 i) := by
  induction fuel generalizing c rank fine D with
  | zero => simpa [hcForwardWalk, npsForwardWalk] using And.intro (rfl : c = c) (And.intro hi h)
  | succ fuel ih =>
    have cEq := hcForwardChoice_coarse s c rank fine (by omega : 2 * D + 1 < M) hD hi h
    have radius : D + ((fuel + 1 : ℕ) : ℤ) = D + 1 + (fuel : ℤ) := by
      push_cast
      ring
    cases hc : npsForwardChoice (rank c) (hcRead s rank (hcRight c)) (hcRead s rank (hcDown c)) with
    | stop =>
      have fineStop : hcForwardWalk s (fuel+1) fine c = (fine,c) := by
        simp only [hcForwardWalk,cEq,hc]
      have rankStop : npsForwardWalk s (fuel+1) rank c = (rank,c) := by
        simp only [npsForwardWalk,hc]
      rw [fineStop, rankStop]
      exact ⟨rfl, hi, fun i => inBand_mono (h i) (by omega)⟩
    | right =>
      have Q := ih (hcRight c) (swapEntries c (hcRight c) rank)
        (hcSlideEdge c (hcRight c) (hc_ne_right c) 1 fine) (D := D+1) (by omega) (by omega)
        (swapEntries_injective _ _ hi)
        (hcSlideEdge_bands _ _ (hc_ne_right c) rank fine (by omega) h)
      simpa only [hcForwardWalk,npsForwardWalk,cEq,hc,radius] using Q
    | down =>
      have Q := ih (hcDown c) (swapEntries c (hcDown c) rank)
        (hcSlideEdge c (hcDown c) (hc_ne_down c) (-1) fine) (D := D+1) (by omega) (by omega)
        (swapEntries_injective _ _ hi)
        (hcSlideEdge_bands _ _ (hc_ne_down c) rank fine (by omega) h)
      simpa only [hcForwardWalk,npsForwardWalk,cEq,hc,radius] using Q

end TableauFleet
