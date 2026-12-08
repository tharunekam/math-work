import LogDerivativeChain
import StationaryCommonFresnel
import TiltedPhaseJets

namespace Fleet687.ClassicalPairs
open Set MeasureTheory

/-- For the logarithm the stationary location itself is the weight. The
quadratic coefficient is the same for every interior Fourier frequency. -/
theorem normalized_log_stationary {a b z U : ℝ} (up : 0 < U)
    (a1 : 1 ≤ a) (b2 : b ≤ 2) (z1 : 1 ≤ z) (z2 : z ≤ 2)
    (left : a ≤ z-z*U^(-(2:ℝ)/5)) (right : z+z*U^(-(2:ℝ)/5) ≤ b) :
    ‖(∫ x in a..b, cisPhase (U*(Real.log x-z⁻¹*x))) -
      cisPhase (U*(Real.log z-1))*((z/Real.sqrt U) • fresnelBlock (-1) (U^((1:ℝ)/10)))‖ ≤
      44*U^(-(3:ℝ)/5) := by
  let F := tiltJet logJet z⁻¹
  have chain (k : ℕ) (x : ℝ) (xp : 0 < x) : HasDerivAt (F k) (F (k+1) x) x :=
    tiltJet_derivative logJet z⁻¹ (fun n ↦ logJet_derivative n xp) k
  have zp : 0 < z := by linarith
  have kp : 0 < (1:ℝ)/z^2 := by positivity
  have root : Real.sqrt (1/z^2) = z⁻¹ := by
    rw [one_div,← inv_pow,Real.sqrt_sq (inv_nonneg.mpr zp.le)]
  have pos {x : ℝ} (hx : x ∈ Icc a b) : 0 < x := by linarith [hx.1]
  have zstat : F 1 z=0 := by simp [F,tiltJet,logJet,one_div]
  have curv : iteratedDeriv 2 (F 0) z = -(1/z^2) := by
    rw [jet_iterated F chain 2 zp]
    norm_num [F,tiltJet,logJet,Nat.factorial] <;> ring
  have neg (x : ℝ) (hx : x ∈ Icc a b) : F 2 x ≤ -(1/4) := by
    have cap := pow_le_pow_left₀ (pos hx).le (hx.2.trans b2) 2
    have q : (1:ℝ)/4 ≤ 1/x^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity [pos hx]) (by norm_num at cap ⊢; exact cap)
    simpa [F,tiltJet,logJet,Nat.factorial,neg_div] using neg_le_neg q
  have third (x : ℝ) (hx : x ∈ Icc a b) : |iteratedDeriv 3 (F 0) x| ≤ 2 := by
    rw [jet_iterated F chain 3 (pos hx)]
    have xp := pos hx
    have power := one_le_pow₀ (a1.trans hx.1) (n:=3)
    have q : (2:ℝ)/x^3 ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    simpa [F,tiltJet,logJet,Nat.factorial,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)/x^3)] using q
  have result := stationary_common_fresnel (F 0) (F 1) (F 2) up (by norm_num : (0:ℝ)<1/4)
    (by norm_num : (0:ℝ) ≤ 2) kp
    (by simpa [root,div_eq_mul_inv,mul_comm z] using left)
    (by simpa [root,div_eq_mul_inv,mul_comm z] using right)
    (fun x hx ↦ chain 0 x (pos hx)) (fun x hx ↦ chain 1 x (pos hx))
    (fun x hx ↦ (chain 2 x (pos hx)).continuousAt.continuousWithinAt) neg zstat curv
    (fun x hx ↦ by
      have xp := pos hx
      change ContDiffAt ℝ 3 (fun y : ℝ ↦ Real.log y-z⁻¹*y) x
      fun_prop (disch := positivity)) third
  have weight : (Real.sqrt U*Real.sqrt (1/z^2))⁻¹ = z/Real.sqrt U := by
    rw [root,mul_inv_rev,inv_inv,div_eq_mul_inv]
  have val : F 0 z = Real.log z-1 := by simp [F,tiltJet,logJet,zp.ne']
  rw [weight,val] at result
  apply result.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [root]
  have eq : 2/(3*(1/z^2)^2)+8*z⁻¹/(1/4)=(2/3)*z^4+32/z := by
    field_simp [zp.ne'] <;> ring
  rw [eq]
  have pow4 := pow_le_pow_left₀ zp.le z2 4
  have inv : 32/z ≤ 32 := (div_le_iff₀ zp).2 (by linarith)
  norm_num at pow4
  linarith

#print axioms normalized_log_stationary
end Fleet687.ClassicalPairs
