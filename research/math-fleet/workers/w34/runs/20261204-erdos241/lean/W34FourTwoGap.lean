import W34FourTwoCount
import W34FourTwoDegree
import W34DensestSubset
import W34AbsPair

/-!
# A finite density-free gap for proper four-positive, two-negative blocks
-/

open scoped BigOperators

namespace W34FourTwoGap

open W34Signed W34FourTwoFamily W34FourTwoCount W34FourTwoDegree
open W34FourTwoComplement W34DensestSubset

theorem density_numeric {k f θ R M : ℝ} (hk : 6 ≤ k) (hθ : 0 ≤ θ) (hR : 0 < R)
    (hf : θ*k^3=f)
    (hdeg : R*θ*(k^3-(k-1)^3) ≤ (3*(k-2)/4)*M)
    (hsum : (k-2)^2*M ≤ 6*R*(k*(k-1)*(k-2)-24*f)) :
    θ ≤ 3/74 := by
  let C := k*(k-1)*(k-2)
  have hC : 0 < C := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hsm : C ≤ k^3 := by
    dsimp only [C]
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ 3*k-2 by linarith)]
  have hF : θ*C ≤ f := hf ▸ mul_le_mul_of_nonneg_left hsm hθ
  have hsmall : R*θ*(3*k*(k-1)) ≤ (3*(k-2)/4)*M := by
    nlinarith only [hdeg, mul_nonneg (le_of_lt hR) hθ]
  have hdeg' := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4*(k-2)/3 by linarith)
  have hlow : 4*θ*(R*C) ≤ (k-2)^2*M := by
    dsimp only [C]
    nlinarith only [hdeg']
  have hhigh : 6*R*(C-24*f) ≤ 6*R*(C-24*(θ*C)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change (k-2)^2*M ≤ 6*R*(C-24*f) at hsum
  have hcmp := hlow.trans (hsum.trans hhigh)
  by_contra h
  have hp := mul_pos (show 0 < 74*θ-3 by linarith) (mul_pos hR hC)
  nlinarith only [hcmp, hp]

theorem proper_four_two_count_bound {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    48 * ((blocks A t).card : ℝ) ≤ (72/37 : ℝ) * (A.card : ℝ)^3 := by
  by_cases h0 : (blocks A t).card = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    positivity
  have hnon : (blocks A t).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B₀, hB₀⟩ := hnon
  have hA : A.Nonempty := Finset.card_pos.mp (by have h := block_six_le hB₀; omega)
  let w : Finset ℕ → ℕ := fun C => (blocks C t).card
  obtain ⟨B, hBA, hBne, hmax⟩ := exists_densest A w hA
  have hθA : 0 < density w A := by
    have hf : (0:ℝ) < (w A : ℝ) := by exact_mod_cast (show 0 < (blocks A t).card by omega)
    have hk : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    exact div_pos hf (pow_pos hk 3)
  have hAB := hmax A (fun _ ha => ha) hA
  have hθB := hθA.trans_le hAB
  have hpos : 0 < (blocks B t).card := by
    by_contra h
    have hW : w B = 0 := by change (blocks B t).card = 0; omega
    simp [density, hW] at hθB
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
  have h6 := block_six_le hC
  have h6R : (6:ℝ) ≤ (B.card:ℝ) := by exact_mod_cast h6
  have hB3' : IsB3 B := by
    intro m₁ m₂ hc₁ hc₂ hs₁ hs₂ heq
    exact hB3 _ _ hc₁ hc₂ (fun i hi => hBA (hs₁ i hi)) (fun i hi => hBA (hs₂ i hi)) heq
  let x := centered t
  obtain ⟨v, hv, hR⟩ := Finset.exists_max_image B (fun i => |x i|) hBne
  have hposR : 0 < |x v| := by
    by_contra h
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
    have h1 : |x a| = 0 := le_antisymm ((hR a ha).trans (le_of_not_gt h)) (abs_nonneg _)
    have h2 : |x b| = 0 := le_antisymm ((hR b hb).trans (le_of_not_gt h)) (abs_nonneg _)
    have ha0 := abs_eq_zero.mp h1
    have hb0 := abs_eq_zero.mp h2
    change (a:ℝ)-(t:ℝ)/2=0 at ha0
    change (b:ℝ)-(t:ℝ)/2=0 at hb0
    have heq : (a:ℝ) = (b:ℝ) := by linarith
    exact hne (by exact_mod_cast heq)
  have hDel := densest_erase_degree hBA hmax hv (by omega)
    (Finset.card_le_card (blocks_mono (show B.erase v ⊆ B from Finset.erase_subset _ _) t))
  have hDel' : density w B * ((B.card:ℝ)^3 - ((B.card:ℝ)-1)^3) ≤
      (degree B t v : ℝ) := by
    change _ ≤ (((blocks B t).filter (fun D => v ∈ D.1 ∪ D.2)).card : ℝ)
    rw [erase_block_loss]
    exact hDel
  have hDeg := degree_abs_bound hB3' t hv (by omega) x (fun _ hb => centered_sum hb)
  have hD := (mul_le_mul_of_nonneg_right hDel' (abs_nonneg (x v))).trans hDeg
  have hG := sum_pair_bound hB3' t (by omega) x hR (fun _ hb => centered_sum hb)
  have hOff := W34AbsPair.card_sub_two_mul_sum_abs_le_offDiag B x
  have hO := mul_le_mul_of_nonneg_left hOff (show 0 ≤ (B.card:ℝ)-2 by linarith)
  have hT := hO.trans hG
  have hd : density w B ≤ 3/74 := by
    apply density_numeric (k := (B.card:ℝ)) (f := ((blocks B t).card:ℝ))
      (R := |x v|) (M := ∑ j ∈ B, |x j|) h6R (le_of_lt hθB) hposR
      (density_mul_card_cube hBne)
    · nlinarith only [hD]
    · nlinarith only [hT]
  have hFinal := mul_le_mul_of_nonneg_right (hAB.trans hd)
    (show 0 ≤ (A.card:ℝ)^3 by positivity)
  rw [density_mul_card_cube hA] at hFinal
  change ((blocks A t).card : ℝ) ≤ _ at hFinal
  linarith

end W34FourTwoGap
