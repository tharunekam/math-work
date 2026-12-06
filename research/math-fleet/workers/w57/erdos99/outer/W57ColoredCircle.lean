import W57ColoredArcs
import W57CircleTranslations

namespace W57.ColoredArcs

/-- Suppose the short steps between equal-color points on a circle belong
to H. A dense circle then has radius at most max(2m, 2|H|). -/
theorem radius_le_of_step_alphabet {m : ℕ} (hm : 0 < m) (P H : Finset ℂ) {D : ℝ}
    (hnorm : ∀ z ∈ P, ‖z‖ = D) (hc : 2 * D ≤ (P.card : ℝ))
    (color : ℂ → Fin m)
    (hsteps : ∀ x ∈ P, ∀ y ∈ P, color x = color y → dist x y < 13 * (m : ℝ) → y - x ∈ H) :
    D ≤ max (2 * (m : ℝ)) (2 * (H.card : ℝ)) := by
  classical
  by_contra! h
  have hD : 2 * (m : ℝ) < D := (le_max_left _ _).trans_lt h
  have hH : 2 * (H.card : ℝ) < D := (le_max_right _ _).trans_lt h
  let pairs := W57.CircleTranslations.stepPairs P H
  let B := pairs.image Prod.fst
  have hcount : B.card ≤ 2 * H.card :=
    Finset.card_image_le.trans (W57.CircleTranslations.stepPairs_card_le P H hnorm)
  have hb : (B.card : ℝ) ≤ 2 * (H.card : ℝ) := by exact_mod_cast hcount
  have hcard : P.card ≤ (P \ B).card + B.card := Finset.card_le_card_sdiff_add_card
  have hcard' : (P.card : ℝ) ≤ ((P \ B).card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard
  obtain ⟨x,hx,y,hy,hxy,hcolor,hclose⟩ := exists_close_pair hm (P \ B) hD.le
    (by linarith : D < ((P \ B).card : ℝ))
    (fun z hz => hnorm z (Finset.mem_sdiff.mp hz).1) color
  have hxP := (Finset.mem_sdiff.mp hx).1
  have hyP := (Finset.mem_sdiff.mp hy).1
  have hp : (x,y) ∈ pairs := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hxP,hyP⟩,sub_ne_zero.mpr hxy.symm,
      hsteps x hxP y hyP hcolor hclose⟩
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem Prod.fst hp)

end W57.ColoredArcs
#print axioms W57.ColoredArcs.radius_le_of_step_alphabet
