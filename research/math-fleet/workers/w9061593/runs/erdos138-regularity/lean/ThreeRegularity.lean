import Iteration
import OrderTwoWindow
import TowerBudget

namespace E138Regularity.OrderTwo

open scoped BigOperators
open E138Regularity
open OMA.E138Regularity

private theorem dyadic_gain_le : stepGain 3 ≤ 1 / (2 : ℝ)^45 := by
  have h : 45 ≤ lossExponent 3 :=
    (by norm_num : 45 ≤ (2:ℕ)^6).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num : 6 ≤ 3 * 2^(3+7)))
  unfold stepGain
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- Quantitative local uniformity on the full five-level tower for three-term progressions. -/
theorem quantitative_three (χ : ℕ → Fin 2) :
    ∃ W : Window (2^(2^(2^(2^(2^(3+9)))))), RegularAtThree (W.colour χ) W.len := by
  obtain ⟨T,lengths,hstart,hend,hfloor,hnext⟩ := tower_schedule (k := 3) (by omega)
  apply uniform_window_of_steps (T := T) (θ := stepGain 3) (lengths := lengths)
    χ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hstart) hend
  intro i hi M hM ψ
  have floorN : (2 : ℕ)^500 ≤ M := (le_max_left _ _).trans ((hfloor i hi.le).trans hM)
  have floorR : (2 : ℝ)^500 ≤ M := by exact_mod_cast floorN
  have hscale : (64/(1/2^45 : ℝ))^8 ≤ (M : ℝ) := by
    rw [show 64/(1/2^45 : ℝ) = 2^51 by norm_num, ← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 51*8 ≤ 500)).trans floorR
  rcases three_window ψ M hscale with hg | ⟨V, hlen, hdens⟩
  · exact Or.inl hg
  · have hMone : 1 ≤ (M : ℝ) := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) floorR
    have hθone : stepGain 3 ≤ 1 := dyadic_gain_le.trans (by norm_num)
    have hθlen : stepGain 3 * (M : ℝ)^stepGain 3 ≤ (V.len : ℝ) := calc
      _ ≤ (M : ℝ)^stepGain 3 := mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hθone
      _ ≤ (M : ℝ)^(1/2^45 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMone dyadic_gain_le
      _ ≤ _ := hlen
    exact Or.inr ⟨V,hnext i hi M V.len hM hθlen,
      (add_le_add (le_refl (density ψ M)) dyadic_gain_le).trans hdens⟩


/-- The witnesses for the case of three terms in the registered local regularity assertion. -/
theorem registered_three (χ : ℕ → Fin 2) :
    ∃ a d M P : ℕ, 0 < d ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ M → 1 ≤ a + t*d ∧
        a + t*d ≤ 2^(2^(2^(2^(2^(3+9)))))) ∧
      (P+1).Prime ∧ 2*M < P+1 ∧ P+1 ≤ 4*M ∧ 1024*3*2^3 ≤ P+1 ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      let F : Fin (P+1) → ℝ := fun x =>
        if 1 ≤ x.val ∧ x.val ≤ M then (if χ (a + x.val*d) = 0 then 1 else 0) - δ else 0
      (∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
        ∏ J : Finset (Fin 2), F (x + ∑ j ∈ J, h j)) <
        ((P+1 : ℕ) : ℝ)^3 * (1 / (4096 * (((3+1:ℕ):ℝ)^3) * (2:ℝ)^3))^4 := by
  obtain ⟨W,P,prime,low,high,size,uniform⟩ := quantitative_three χ
  refine ⟨W.start,W.step,W.len,P,W.positive,W.fit,prime,low,high,size,
    density (W.colour χ) W.len,density_nonneg _ _,density_le_one _ _,?_⟩
  have scale : 4096 * (((3+1:ℕ):ℝ)^3) * (2:ℝ)^3 = 2^21 := by norm_num
  rw [scale]
  exact uniform

end E138Regularity.OrderTwo
