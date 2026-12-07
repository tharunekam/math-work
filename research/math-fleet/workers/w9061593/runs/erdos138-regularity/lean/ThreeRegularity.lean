import Iteration
import OrderTwoWindow
import TowerBudget

namespace E138Regularity.OrderTwo

open E138Regularity
open OMA.E138Regularity

private theorem dyadic_gain_le : stepGain 3 ≤ 1 / (2 : ℝ)^45 := by
  have h : 45 ≤ lossExponent 3 :=
    (by norm_num : 45 ≤ (2:ℕ)^6).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num : 6 ≤ 3 * 2^(3+7)))
  change 1 / (2 : ℝ)^lossExponent 3 ≤ _
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- Quantitative local uniformity on the full five-level tower for three-term progressions. -/
theorem quantitative_three (χ : ℕ → Fin 2) :
    ∃ W : Window (2^(2^(2^(2^(2^(3+9)))))), RegularAtThree (W.colour χ) W.len := by
  obtain ⟨T,lengths,hstart,hend,hfloor,hnext⟩ := tower_schedule (k := 3) (by omega)
  apply uniform_window_of_steps (T := T) (θ := stepGain 3) (lengths := lengths)
    χ (by omega) hend
  intro i hi M hM ψ
  have floorN : (2 : ℕ)^500 ≤ M := (le_max_left _ _).trans ((hfloor i hi.le).trans hM)
  have floorR : (2 : ℝ)^500 ≤ M := by exact_mod_cast floorN
  have hscale : (64/(1/2^45 : ℝ))^8 ≤ (M : ℝ) :=
    (by norm_num : (64/(1/2^45 : ℝ))^8 ≤ 2^500).trans floorR
  rcases three_window ψ M hscale with hg | ⟨V, hlen, hdens⟩
  · exact Or.inl hg
  · have hMone : 1 ≤ (M : ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 2^500) floorR
    have hθone : stepGain 3 ≤ 1 := dyadic_gain_le.trans (by norm_num)
    have hθlen : stepGain 3 * (M : ℝ)^stepGain 3 ≤ (V.len : ℝ) := calc
      _ ≤ (M : ℝ)^stepGain 3 := mul_le_of_le_one_left (by positivity) hθone
      _ ≤ (M : ℝ)^(1/2^45 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMone dyadic_gain_le
      _ ≤ _ := hlen
    exact Or.inr ⟨V,hnext i hi M V.len hM hθlen,
      (add_le_add_left dyadic_gain_le _).trans hdens⟩

end E138Regularity.OrderTwo
