import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import CanonicalExplicit

namespace Fleet687.ExplicitSplit

open Filter Chebyshev

/-- The truncated explicit formula bounds the endpoint errors at the chosen height.
The elementary prime-power estimate transfers the same conclusion from psi to theta. -/
theorem remainder : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H1 := by
  obtain ⟨c, explicit⟩ := (Â.ar6 : È.EF)
  let C := max c 0
  have C₀ : 0 ≤ C := le_max_right _ _
  have controlE := È.𝔞 (by norm_num : (1329:ℝ)/2128 < 5/8) (128*C)
  have controlP := È.𝔞 (by norm_num : (1:ℝ)/2 < 5/8) 128
  have castTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have heightTop : Tendsto (fun n : ℕ => (n:ℝ)^((799:ℝ)/2128)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 799/2128)).comp castTop
  filter_upwards [castTop.eventually controlE, castTop.eventually controlP,
    castTop.eventually_ge_atTop (Real.exp 1), heightTop.eventually_ge_atTop 2] with n e p large high
  let x : ℝ := n
  let h := x^((5:ℝ)/8)
  let T := x^((799:ℝ)/2128)
  let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (y:ℂ)^ρ / ρ
  change 128*C*(x^((1329:ℝ)/2128)*Real.log x^2) ≤ h at e
  change 128*(x^((1:ℝ)/2)*Real.log x^2) ≤ h at p
  change Real.exp 1 ≤ x at large
  change 2 ≤ T at high
  have x₂ : 2 ≤ x := (by linarith [Real.add_one_le_exp (1:ℝ)] : 2 ≤ Real.exp 1).trans large
  have x₀ : 0 < x := by linarith
  have x₁ : 1 ≤ x := by linarith
  have h₀ : 0 ≤ h := Real.rpow_nonneg x₀.le _
  have hle : h ≤ x := (Real.rpow_le_rpow_of_exponent_le x₁ (by norm_num : (5:ℝ)/8 ≤ 1)).trans_eq
    (Real.rpow_one _)
  have tx : T ≤ x := (Real.rpow_le_rpow_of_exponent_le x₁ (by norm_num : (799:ℝ)/2128 ≤ 1)).trans_eq
    (Real.rpow_one _)
  have t₀ : 0 < T := by linarith
  have l₁ : 1 ≤ Real.log x := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) large
  have split : x/T = x^((1329:ℝ)/2128) := by
    calc
      _ = x^(1:ℝ)/x^((799:ℝ)/2128) := by rw [Real.rpow_one]
      _ = x^((1:ℝ)-799/2128) := (Real.rpow_sub x₀ _ _).symm
      _ = _ := by norm_num
  let E : ℝ → ℂ := fun y => ((theta y:ℝ):ℂ)-(y:ℂ)+Z y
  have endpoint (y : ℝ) (lo : x ≤ y) (hi : y ≤ 2*x) : ‖E y‖ ≤ h/8 := by
    have y₁ : 1 ≤ y := x₁.trans lo
    have y₀ : 0 < y := x₀.trans_le lo
    have ly : 0 ≤ Real.log y := Real.log_nonneg y₁
    have logBound : Real.log y ≤ 2*Real.log x := by
      have up : y ≤ x*x := hi.trans (mul_le_mul_of_nonneg_right x₂ x₀.le)
      calc
        _ ≤ Real.log (x*x) := Real.log_le_log y₀ up
        _ = _ := by rw [Real.log_mul x₀.ne' x₀.ne']; ring
    have sqrtBound : Real.sqrt y ≤ 2*x^((1:ℝ)/2) := by
      calc
        _ ≤ Real.sqrt (4*x) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
            Real.sqrt_eq_rpow]
    have psiError := explicit y T (x₂.trans lo) high (tx.trans lo)
    change ‖((psi y:ℝ):ℂ) - (y:ℂ) + Z y‖ ≤ c*y*Real.log y^2/T at psiError
    have major : c*y*Real.log y^2/T ≤ C*(2*x)*(2*Real.log x)^2/T := by
      calc
        _ ≤ C*y*Real.log y^2/T :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c 0) y₀.le)
              (sq_nonneg _)) t₀.le
        _ ≤ _ := by gcongr
    have emain : C*(2*x)*(2*Real.log x)^2/T =
        8*C*(x^((1329:ℝ)/2128)*Real.log x^2) := by rw [← split]; ring
    have primePowers : psi y - theta y ≤ 8*(x^((1:ℝ)/2)*Real.log x^2) := by
      calc
        _ ≤ 2*Real.sqrt y*Real.log y := psi_sub_theta_le y₁
        _ ≤ 2*(2*x^((1:ℝ)/2))*(2*Real.log x) := by gcongr
        _ = 8*x^((1:ℝ)/2)*Real.log x := by ring
        _ ≤ 8*x^((1:ℝ)/2)*Real.log x^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.log x-1)]) (by positivity)
        _ = _ := by ring
    have expanded : E y =
        (((psi y:ℝ):ℂ)-(y:ℂ)+Z y) - ((psi y-theta y:ℝ):ℂ) := by
      dsimp only [E]
      push_cast
      ring
    calc
      _ ≤ ‖((psi y:ℝ):ℂ)-(y:ℂ)+Z y‖ + ‖((psi y-theta y:ℝ):ℂ)‖ := by
        rw [expanded]
        exact norm_sub_le _ _
      _ ≤ h/8 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (theta_le_psi y))]
        nlinarith [psiError.trans (major.trans_eq emain)]
  change ‖((theta (x+h) - theta x - h : ℝ):ℂ) + (Z (x+h)-Z x)‖ ≤ h/4
  have regroup : ((theta (x+h) - theta x - h : ℝ):ℂ) + (Z (x+h)-Z x) = E (x+h)-E x := by
    dsimp only [E]
    push_cast
    ring
  rw [regroup]
  exact (norm_sub_le _ _).trans (by linarith [endpoint (x+h) (by linarith) (by linarith),
    endpoint x le_rfl (by linarith)])

#print axioms remainder

end Fleet687.ExplicitSplit
