import SlideRounding

namespace TableauFleet

open OMA.S_mo_270482

/-- Strict coarse ranks recover the standard order even from a weak row
inequality in the bounded tableau. -/
theorem standard_order_of_bands {shape : YoungDiagram} {k : ℕ} (t : HCTableau shape k)
    (L : Labeling shape.cells) {M D : ℤ} (gap : 2 * D + 1 < M) (hd : 0 ≤ D)
    (h : ∀ c ∈ shape.cells, InBand M D (paddedRank shape.cells L c) (hcTableauGrid t c)) :
    (∀ a b : ↥shape.cells, a.val.1 = b.val.1 → a.val.2 < b.val.2 → L a < L b) ∧
    (∀ a b : ↥shape.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → L a < L b) := by
  constructor
  · rintro ⟨⟨i,j⟩,ha⟩ ⟨⟨i',j'⟩,hb⟩ hr hj
    change i = i' at hr
    subst i'
    have hn : (i,j) ≠ (i,j') := fun he => (ne_of_lt hj) (congrArg Prod.snd he)
    have hc := ((inBand_compare gap hd (h _ ha) (h _ hb)
      ((paddedRank_injective _ L).ne hn)).2.1).1 (t.rows hj hb)
    simp only [paddedRank, dif_pos ha, dif_pos hb] at hc
    apply Fin.lt_def.mpr
    omega
  · rintro ⟨⟨i,j⟩,ha⟩ ⟨⟨i',j'⟩,hb⟩ hc hi
    change j = j' at hc
    subst j'
    have hn : (i,j) ≠ (i',j) := fun he => (ne_of_lt hi) (congrArg Prod.fst he)
    have hh := ((inBand_compare gap hd (h _ ha) (h _ hb)
      ((paddedRank_injective _ L).ne hn)).1).1 (t.cols hi hb)
    simp only [paddedRank, dif_pos ha, dif_pos hb] at hh
    apply Fin.lt_def.mpr
    omega

def StandardSlideRel (shape : YoungDiagram) (L : Labeling shape.cells)
    (out : StandardTableau shape.cells × HCSignedHook shape.cells) : Prop :=
  npsForward shape.cells (paddedRank shape.cells L) =
    (paddedRank shape.cells out.1.val, hcHookGrid out.2) ∧
  npsBackward shape.cells (paddedRank shape.cells out.1.val) (hcHookGrid out.2) =
    some (paddedRank shape.cells L, fun _ => 0)

theorem hcHookGrid_injective (shape : YoungDiagram) :
    Function.Injective (@hcHookGrid shape) := by
  intro A B he
  funext c
  apply Subtype.ext
  simpa only [hcHookGrid, dif_pos c.property] using congrFun he c.val

theorem standardSlide_right_unique {shape : YoungDiagram} {L : Labeling shape.cells}
    {x y : StandardTableau shape.cells × HCSignedHook shape.cells}
    (hx : StandardSlideRel shape L x) (hy : StandardSlideRel shape L y) : x = y := by
  have he := hx.1.symm.trans hy.1
  apply Prod.ext
  · exact Subtype.ext (paddedRank_inj _ (congrArg Prod.fst he))
  · exact hcHookGrid_injective _ (congrArg Prod.snd he)

theorem standardSlide_left_unique {shape : YoungDiagram} {L K : Labeling shape.cells}
    {x : StandardTableau shape.cells × HCSignedHook shape.cells}
    (hL : StandardSlideRel shape L x) (hK : StandardSlideRel shape K x) : L = K := by
  have he := Option.some.inj (hL.2.symm.trans hK.2)
  exact paddedRank_inj _ (congrArg Prod.fst he)

/-- The continuous-looking spacing is an integer. It is required to exceed
twice the total perturbation in one forward-plus-backward round trip. -/
theorem standardSlide_forward_total (shape : YoungDiagram) (M : ℕ) (pos : 0 < M)
    (rows : ∀ c ∈ shape.cells, c.1 < M)
    (gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ))
    (e : HCTraceEquiv shape (M * (shape.card + 1))) (L : Labeling shape.cells) :
    ∃ z, StandardSlideRel shape L z := by
  let s := shape.cells
  let input := liftRankContent shape.cells L M rows
  let Q := e.equiv input
  have hf : 0 ≤ forwardCost s := by positivity
  have hb : 0 ≤ backwardCost s := by positivity
  have initial (i : Cell) (hi : i ∈ s) :
      InBand M 0 (paddedRank s L i) (hcContentGrid input i) := by
    simp [input, hcContentGrid, liftRankContent, hi, s, InBand] at *
  obtain ⟨K, fwd, bands⟩ := forward_signed_bands e input L
    (M := (M : ℤ)) (D := 0) (by dsimp [s] at hf hb; omega) (by decide) initial
  have mid (i : Cell) (hi : i ∈ s) :
      InBand M (forwardCost s) (paddedRank s K i) (hcTableauGrid Q.1 i) := by
    simpa only [zero_add] using bands i hi
  have ord := standard_order_of_bands Q.1 K (M := (M : ℤ))
    (D := forwardCost s) (by dsimp [s] at hf hb ⊢; omega) hf mid
  obtain ⟨L', back, finish⟩ := backward_signed_bands e Q.1 Q.2 K gap hf mid
  have eQ : e.equiv.symm (Q.1,Q.2) = input := e.equiv.symm_apply_apply input
  have same : L' = L :=
    labeling_eq_of_close (M := (M : ℤ)) (D := forwardCost s + backwardCost s) (E := 0)
      (by positivity) (by dsimp [s] at hf hb ⊢; omega) L' L (hcContentGrid input)
      (fun i hi => by simpa only [eQ] using finish i hi) initial
  subst L'
  exact ⟨(⟨K,ord⟩,Q.2), fwd, back⟩

theorem standardSlide_backward_total (shape : YoungDiagram) (M : ℕ) (pos : 0 < M)
    (gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ))
    (e : HCTraceEquiv shape (M * (shape.card + 1)))
    (z : StandardTableau shape.cells × HCSignedHook shape.cells) :
    ∃ L, StandardSlideRel shape L z := by
  let s := shape.cells
  let T := liftRankTableau shape z.1 M pos
  let H := z.2
  let input := e.equiv.symm (T,H)
  have hf : 0 ≤ forwardCost s := by positivity
  have hb : 0 ≤ backwardCost s := by positivity
  have initial (i : Cell) (hi : i ∈ s) :
      InBand M 0 (paddedRank s z.1.val i) (hcTableauGrid T i) := by
    rcases i with ⟨a,b⟩
    have cell : (a,b) ∈ shape.cells := hi
    let value := (M : ℤ) * paddedRank shape.cells z.1.val (a,b)
    change InBand (M : ℤ) 0 (paddedRank shape.cells z.1.val (a,b))
      (if (a,b) ∈ shape.cells then value else 1)
    rw [if_pos cell]
    constructor <;> simp [value]
  obtain ⟨L, back, bands⟩ := backward_signed_bands e T H z.1.val
    (M := (M : ℤ)) (D := 0) (by dsimp [s] at hf hb; omega) (by decide) initial
  have mid (i : Cell) (hi : i ∈ s) :
      InBand M (backwardCost s) (paddedRank s L i) (hcContentGrid input i) := by
    simpa only [zero_add] using bands i hi
  obtain ⟨K, fwd, finish⟩ := forward_signed_bands e input L (M := (M : ℤ))
    (D := backwardCost s) (by dsimp [s] at hf hb ⊢; omega) hb mid
  have eQ : e.equiv input = (T,H) := e.equiv.apply_symm_apply (T,H)
  have same : K = z.1.val :=
    labeling_eq_of_close (M := (M : ℤ)) (D := backwardCost s + forwardCost s) (E := 0)
      (by positivity) (by dsimp [s] at hf hb ⊢; omega) K z.1.val (hcTableauGrid T)
      (fun i hi => by simpa only [eQ] using finish i hi) initial
  subst K
  exact ⟨L, by simpa only [eQ] using fwd, back⟩

/-- Ordinary standard hook sliding follows from the bounded algorithm with
its literal forward and inverse traces. -/
noncomputable def standardSlidesAt (shape : YoungDiagram) (M : ℕ) (pos : 0 < M)
    (rows : ∀ c ∈ shape.cells, c.1 < M)
    (gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ))
    (e : HCTraceEquiv shape (M * (shape.card + 1))) :
    (StandardTableau shape.cells × HookTabloid shape.cells) ≃ Labeling shape.cells := by
  choose g hg using standardSlide_forward_total shape M pos rows gap e
  have injective : Function.Injective g := by
    intro a b h
    apply standardSlide_left_unique (hg a)
    rw [h]
    exact hg b
  have surjective : Function.Surjective g := by
    intro z
    obtain ⟨L,hL⟩ := standardSlide_backward_total shape M pos gap e z
    exact ⟨L, standardSlide_right_unique (hg L) hL⟩
  exact ((Equiv.refl _).prodCongr (hookToSigned shape.cells)).trans
    (Equiv.ofBijective g ⟨injective,surjective⟩).symm

end TableauFleet
