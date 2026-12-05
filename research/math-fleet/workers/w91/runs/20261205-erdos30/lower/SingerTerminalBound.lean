import SingerScoreEnvelope
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact real arithmetic for the ten-point test at frequency 8π/3. -/

open scoped BigOperators

namespace W91.SingerTerminalBound

open W91.SingerCumulativeLags W91.SingerScoreEnvelope

noncomputable def magnitude (j : ℕ) : ℝ :=
  match j with
  | 1 => 69759/100
  | 2 => 59847/100
  | 3 => 1911/4
  | 4 => 8773/25
  | 5 => 23337/100
  | 6 => 6823/50
  | 7 => 3267/50
  | 8 => 557/25
  | 9 => 4
  | _ => 0

private theorem frequency_cos : Real.cos (8*Real.pi/3) = -(1/2:ℝ) := by
  rw [show 8*Real.pi/3 = (Real.pi-Real.pi/3)+2*Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem magnitude_bound (h : Fin 9) :
    Real.sqrt (coefficient (h.val+1)^2 -
      2*coefficient (h.val+1)*coefficient (h.val+2)*Real.cos (8*Real.pi/3) +
      coefficient (h.val+2)^2) ≤ magnitude (h.val+1) := by
  rw [frequency_cos]
  apply Real.sqrt_le_iff.mpr
  fin_cases h <;> norm_num [coefficient,magnitude]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- Both ends of the common deficit interval give weighted transport below 15. -/
theorem weighted_budget_le (W : ℕ → ℝ) (α : ℝ)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ excess) (hfirst : W 1 ≤ 2*excess)
    (hlater : ∀ n : ℕ, n+2 ≤ 9 → W (n+2) ≤
      2*(leftBudget α (n+1)+(((n+2:ℕ):ℝ)+1/2-cut)*heightBudget α (n+1))) :
    (∑ h : Fin 9, magnitude (h.val+1)*W (h.val+1)) ≤ 15 := by
  have h2 := hlater 0 (by decide)
  have h3 := hlater 1 (by decide)
  have h4 := hlater 2 (by decide)
  have h5 := hlater 3 (by decide)
  have h6 := hlater 4 (by decide)
  have h7 := hlater 5 (by decide)
  have h8 := hlater 6 (by decide)
  have h9 := hlater 7 (by decide)
  norm_num [leftBudget,heightBudget,hingeTerm,tailTerm,excess,noise,cut,
    Fin.sum_univ_succ,magnitude] at hfirst h2 h3 h4 h5 h6 h7 h8 h9 hα₁ ⊢
  linarith only [hfirst,h2,h3,h4,h5,h6,h7,h8,h9,hα₀,hα₁]

/-- The endpoint bounds on π and √3 leave a strict negative score. -/
theorem upperScore_negative (W : ℕ → ℝ) (α : ℝ)
    (hW : ∀ j, 0 ≤ W j) (hα₀ : 0 ≤ α) (hα₁ : α ≤ excess)
    (hfirst : W 1 ≤ 2*excess)
    (hlater : ∀ n : ℕ, n+2 ≤ 9 → W (n+2) ≤
      2*(leftBudget α (n+1)+(((n+2:ℕ):ℝ)+1/2-cut)*heightBudget α (n+1))) :
    upperScore (8*Real.pi/3) W < 0 := by
  let t := 8*Real.pi/3
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 176/21 := by dsimp [t]; linarith only [Real.pi_lt_d4]
  have hroot : (433/250:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have ratio : (433/250:ℝ)/(176/21) ≤ Real.sqrt 3/t := by
    apply (le_div_iff₀ ht).mpr
    calc
      (433/250:ℝ)/(176/21)*t ≤ (433/250:ℝ)/(176/21)*(176/21) :=
        mul_le_mul_of_nonneg_left ht' (by norm_num)
      _ = 433/250 := by norm_num
      _ ≤ _ := hroot
  let z (h : Fin 9) := Real.sqrt (coefficient (h.val+1)^2 -
    2*coefficient (h.val+1)*coefficient (h.val+2)*Real.cos t+coefficient (h.val+2)^2)
  have hw : (∑ h : Fin 9, (|t| * z h)*W (h.val+1)) ≤
      t*∑ h : Fin 9, magnitude (h.val+1)*W (h.val+1) := by
    rw [Finset.mul_sum,abs_of_pos ht]
    apply Finset.sum_le_sum
    intro h _
    calc
      (t*z h)*W (h.val+1) ≤ (t*magnitude (h.val+1))*W (h.val+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (magnitude_bound h) ht.le) (hW _)
      _ = _ := mul_assoc _ _ _
  have hscore := hw.trans ((mul_le_mul_of_nonneg_left
    (weighted_budget_le W α hα₀ hα₁ hfirst hlater) ht.le).trans
      (mul_le_mul_of_nonneg_right ht' (show (0:ℝ) ≤ 15 by norm_num)))
  change 446-2*(Real.sqrt 3/t)*(427+378+312+238+165+102+53+20+4)+
    2*(∑ h : Fin 9, (|t| * z h)*W (h.val+1)) < 0
  linarith only [ratio,hscore]

end W91.SingerTerminalBound
