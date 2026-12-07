import HigherDerivativeScale
import OrbitRectangleScale

namespace E138Regularity.Higher

open E138Regularity OMA.E138Regularity

theorem orbit_cost_le_majorant (k : ℕ) :
    (2:ℝ)^220*Real.log (3/derivativeDelta k)^12 ≤ (orbitCostMajorant k : ℝ) := by
  let e := deltaExponent k
  have pos := (derivative_delta_bounds k).1
  have half := (derivative_delta_bounds k).2
  have lp : 0 ≤ Real.log (3/derivativeDelta k) := Real.log_nonneg
    ((le_div_iff₀ pos).mpr (by linarith))
  have dyadic : 3/derivativeDelta k ≤ (2:ℝ)^(e+2) := by
    unfold derivativeDelta
    rw [div_inv_eq_mul,pow_add]
    change 3*(2:ℝ)^e ≤ (2:ℝ)^e*2^2
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) e]
  have logCap : Real.log (3/derivativeDelta k) ≤ ((e+2:ℕ):ℝ) := by
    have cmp := Real.log_le_log (div_pos (by norm_num) pos) dyadic
    rw [Real.log_pow] at cmp
    exact cmp.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9]))
  have costBound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp logCap 12)
    (by positivity : 0 ≤ (2:ℝ)^220)
  simpa only [orbitCostMajorant,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,e,deltaExponent]
    using costBound

/-- The arithmetic reserve implies p times the fourth power of the
registered averaged derivative signal is at least 32. -/
theorem registered_rectangle_margin (k : ℕ) {p H : ℕ}
    (size : 2^(2^(3*2^(k+7))) ≤ p) (density : p ≤ 4*derivativeFiberDenom k * H) :
    let c := (2:ℝ)^220*Real.log (3/derivativeDelta k)^12
    32 ≤ (p : ℝ) * ((H : ℝ)/(p : ℝ)*Real.exp (-c))^4 := by
  intro c
  let d : ℝ := 4*(derivativeFiberDenom k : ℝ)
  let C := orbitCostMajorant k
  have hp : 0 < (p : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) size
  have hd : 0 < d := by dsimp [d,derivativeFiberDenom]; positivity
  have dens : 1/d ≤ (H:ℝ)/p := by
    apply (div_le_div_iff₀ hd hp).mpr
    have hc : (p : ℝ) ≤ 4*(derivativeFiberDenom k:ℝ)*(H:ℝ) := by exact_mod_cast density
    dsimp [d]
    linarith only [hc]
  have num : 32*d^4*(2:ℝ)^(8*C) ≤ p := by
    have hc := (registered_gain_pays_rectangle_collisions k).trans size
    dsimp [d,C]
    exact_mod_cast hc
  have log2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have cmp : 4*c ≤ ((8*C:ℕ):ℝ)*Real.log 2 := by
    have lo := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (8*C))
    push_cast at lo ⊢
    have base : c ≤ (C:ℝ) := orbit_cost_le_majorant k
    linarith only [lo,base]
  have pow_ge : Real.exp (4*c) ≤ (2:ℝ)^(8*C) := by
    have hx := Real.exp_le_exp.mpr cmp
    rwa [← Real.log_pow, Real.exp_log (pow_pos (by norm_num : (0:ℝ)<2) _)] at hx
  have reserve : 32*d^4*Real.exp (4*c) ≤ p :=
    (mul_le_mul_of_nonneg_left pow_ge (by positivity)).trans num
  have exact_weight : (Real.exp (-c))^4 = (Real.exp (4*c))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    norm_num <;> ring
  have lower : 32 ≤ (p:ℝ)*((1/d)*Real.exp (-c))^4 := by
    calc
      32 ≤ (p:ℝ)/(d^4*Real.exp (4*c)) :=
        (le_div_iff₀ (mul_pos (pow_pos hd _) (Real.exp_pos _))).mpr (by linarith only [reserve])
      _ = _ := by rw [mul_pow,exact_weight]; field_simp
  apply lower.trans
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact pow_le_pow_left₀ (mul_nonneg (one_div_nonneg.mpr hd.le) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right dens (Real.exp_pos _).le) _

end E138Regularity.Higher
