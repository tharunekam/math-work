import HookContentSlides
import StandardSlide

namespace TableauFleet

/-- Ordinary jeu de taquin compares the distinct coarse entries. -/
def npsForwardChoice (a : ℤ) : Option ℤ → Option ℤ → HCDirection
  | none, none => .stop
  | some b, none => if a < b then .stop else .right
  | none, some c => if a < c then .stop else .down
  | some b, some c =>
      if a < b ∧ a < c then .stop else if b < c then .right else .down

theorem npsForward_both {M D a b c x y z : ℤ}
    (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hc : InBand M D c z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hcForwardChoice x (some y) (some z) = npsForwardChoice a (some b) (some c) := by
  unfold hcForwardChoice npsForwardChoice
  rw [(inBand_compare hm hd ha hb hab).2.1, (inBand_compare hm hd ha hc hac).1,
    (inBand_compare hm hd hb hc hbc).2.2]

theorem npsForward_horiz {M D a b x y : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hab : a ≠ b) :
    hcForwardChoice x (some y) none = npsForwardChoice a (some b) none := by
  unfold hcForwardChoice npsForwardChoice
  rw [(inBand_compare hm hd ha hb hab).2.1]

theorem npsForward_vert {M D a b x y : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hab : a ≠ b) :
    hcForwardChoice x none (some y) = npsForwardChoice a none (some b) := by
  unfold hcForwardChoice npsForwardChoice
  rw [(inBand_compare hm hd ha hb hab).1]

theorem npsBackward_both {M D a b x y : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hab : a ≠ b) :
    hcBackwardChoice (some x) (some y) =
      (if b < a then HCDirection.right else HCDirection.down) := by
  unfold hcBackwardChoice
  have hx : x - 1 > y ↔ b < a := by
    have he := (inBand_compare hm hd hb ha hab.symm).2.2
    omega
  rw [hx]

def swapEntries {ι : Type*} [DecidableEq ι] (a b : ι) (entry : ι → ℤ) (c : ι) : ℤ :=
  if c = a then entry b else if c = b then entry a else entry c

theorem hcSlideEdge_bands {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (coarse fine : ι → ℤ) {M D step : ℤ} (hs : -1 ≤ step ∧ step ≤ 1)
    (h : ∀ c, InBand M D (coarse c) (fine c)) (c : ι) :
    InBand M (D + 1) (swapEntries a b coarse c) (hcSlideEdge a b hab step fine c) := by
  by_cases hca : c = a
  · subst c
    simpa [swapEntries, hcSlideEdge, hab] using inBand_add M D (coarse b) (fine b) step 1 (h b) hs
  by_cases hcb : c = b
  · subst c
    simpa [swapEntries, hcSlideEdge, hab.symm] using
      inBand_add M D (coarse a) (fine a) 0 1 (h a) (by omega)
  · simpa [swapEntries, hcSlideEdge, hca, hcb] using
      inBand_add M D (coarse c) (fine c) 0 1 (h c) (by omega)

theorem hcSlideEdge_symm_bands {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (coarse fine : ι → ℤ) {M D step : ℤ} (hs : -1 ≤ step ∧ step ≤ 1)
    (h : ∀ c, InBand M D (coarse c) (fine c)) (c : ι) :
    InBand M (D + 1) (swapEntries a b coarse c) ((hcSlideEdge a b hab step).symm fine c) := by
  by_cases hca : c = a
  · subst c
    simpa [swapEntries, hcSlideEdge, hab] using
      inBand_add M D (coarse b) (fine b) 0 1 (h b) (by omega)
  by_cases hcb : c = b
  · subst c
    simpa [swapEntries, hcSlideEdge, hab.symm, sub_eq_add_neg] using
      inBand_add M D (coarse a) (fine a) (-step) 1 (h a) (by omega)
  · simpa [swapEntries, hcSlideEdge, hca, hcb] using
      inBand_add M D (coarse c) (fine c) 0 1 (h c) (by omega)

end TableauFleet
