import W57ColoredArcs
import W57TubePairs

namespace W57.ColoredArcs

/-- With bounded errors, the near realizations of a displacement occupy two
short projection intervals. Delete their starts, then use the colored arc bound. -/
theorem card_le_of_approx_alphabet {m : ℕ} (hm : 0 < m) (Q H : Finset ℂ) {D η : ℝ}
    (hD : 4*(13*(m : ℝ)+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hn : ∀ x ∈ Q, ‖x‖ = D)
    (hs : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 1 ≤ dist x y) (color : ℂ → Fin m)
    (hsteps : ∀ x ∈ Q, ∀ y ∈ Q, color x = color y → dist x y < 13 * (m : ℝ) →
      ∃ t ∈ H, ‖(y-x)-t‖ ≤ η) :
    (Q.card : ℝ) ≤ D + (H.card : ℝ)*(12*D*η+2) := by
  classical
  let L := 13*(m : ℝ)
  let U := H.biUnion (fun t => W57.TubeProjection.pairs Q t L η)
  let B := U.image Prod.fst
  have hu : (U.card : ℝ) ≤ (H.card : ℝ)*(12*D*η+2) :=
    W57.TubeProjection.finite_steps_card_le Q H (show 0 ≤ L by dsimp [L]; positivity) hD hη hη' hn hs
  have hbn : B.card ≤ U.card := Finset.card_image_le
  have hb : (B.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hbn
  have hgood : ((Q \ B).card : ℝ) ≤ D := by
    by_contra! h
    obtain ⟨x,hx,y,hy,hxy,he,hclose⟩ := exists_close_pair hm (Q \ B)
      (by linarith [show 0 ≤ (m : ℝ) by positivity]) h
      (fun _ hz => hn _ (Finset.mem_sdiff.mp hz).1) color
    have hxQ := (Finset.mem_sdiff.mp hx).1
    have hyQ := (Finset.mem_sdiff.mp hy).1
    obtain ⟨t,ht,herr⟩ := hsteps x hxQ y hyQ he hclose
    have hlen : ‖y-x‖ ≤ L := by simpa only [← dist_eq_norm,dist_comm y x] using hclose.le
    have hp : (x,y) ∈ U := Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hxQ,hyQ⟩,hxy,hlen,herr⟩⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem Prod.fst hp)
  have hcard : Q.card ≤ (Q \ B).card + B.card := Finset.card_le_card_sdiff_add_card
  have hreal : (Q.card : ℝ) ≤ ((Q \ B).card : ℝ)+(B.card : ℝ) := by exact_mod_cast hcard
  linarith only [hreal,hgood,hb,hu]

end W57.ColoredArcs
#print axioms W57.ColoredArcs.card_le_of_approx_alphabet
