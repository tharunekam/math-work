import Mathlib

namespace FleetHelpers.RankEightMarkedBound
noncomputable section

def cleanFloor (p : ℝ) : ℝ := 1-396*p*(1-p)/(5*(64-63*p))

def polynomial (p : ℝ) : ℝ :=
  319883200+2230063877*p-5799946689*p^2+3237343200*p^3

/-- The two upper-level clique steps, with the two-colour Jensen estimate in the first
step, imply a density-dependent lower bound on the probability of a deficient simplex. -/
theorem clean_floor (p x q : ℝ) (hp : 0<p) (cap : p≤7/8) (hx : 0≤x)
    (first : 9*(64-63*p)*x^2-8*(81*p*(1-p))*x≤(81*p*(1-p))*q)
    (last : 10*q≤8*x) : cleanFloor p ≤ 1-x := by
  have pos : 0<64-63*p := by linarith
  have u : 0≤81*p*(1-p) := by have : 0≤1-p := by linarith; positivity
  have b := mul_le_mul_of_nonneg_left last u
  have h : x*(45*(64-63*p)*x-44*(81*p*(1-p)))≤0 := by nlinarith only [first,b]
  by_cases zero : x=0
  · rw [zero,sub_zero]
    dsimp [cleanFloor]
    have a : 0≤396*p*(1-p)/(5*(64-63*p)) := by
      have : 0≤1-p := by linarith
      positivity
    linarith
  · have nz : 0<x := lt_of_le_of_ne hx (Ne.symm zero)
    have reduced := (mul_nonpos_iff_of_pos_left nz).mp h
    dsimp [cleanFloor]
    have div : x ≤ 396*p*(1-p)/(5*(64-63*p)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [reduced]
    linarith

/-- Combine the two distinct lower estimates for the host charge at fixed rational
conditional tangents on present and missing r-faces. -/
theorem necessary (p m s U gamma : ℝ) (cap : p≤7/8) (cover : cleanFloor p≤m+s)
    (moment : U≤16+45*p-72*p^2) (direct : 16*m+9*s≤U)
    (tree : 16/55+(864/55)*gamma+(29/5)*s≤U)
    (tangent : (254/8775)*(8-9*p-s)+(308/8775)*m-
      (1-p)*(2/15)^2-p*(1/325)^2 ≤ gamma) : 0≤polynomial p := by
  let L : ℝ := 85691/17875
  let c := cleanFloor p
  have cov : c≤m+s := cover
  have a : 16*c-7*s≤U := by linarith only [cov,direct]
  have b : 16/55+(864/55)*((254/8775)*(8-9*p)+(308/8775)*c-
      (1-p)*(2/15)^2-p*(1/325)^2)+L*s≤U := by
    dsimp [L]
    linarith only [cov,tangent,tree]
  have mix := add_le_add (mul_le_mul_of_nonneg_left a (show 0≤L by norm_num [L]))
    (mul_le_mul_of_nonneg_left b (show (0:ℝ)≤7 by norm_num))
  have bound : 16*L*c+7*(16/55+(864/55)*((254/8775)*(8-9*p)+(308/8775)*c-
      (1-p)*(2/15)^2-p*(1/325)^2)) ≤ (7+L)*(16+45*p-72*p^2) := by
    have z := mul_le_mul_of_nonneg_left moment (show 0≤7+L by norm_num [L])
    dsimp [L] at mix z ⊢
    linarith only [mix,z]
  have denominator : 0<5*(64-63*p) := by linarith
  have exactc : c*(5*(64-63*p))=5*(64-63*p)-396*p*(1-p) := by
    dsimp [c,cleanFloor]
    field_simp [denominator.ne'] <;> ring
  have mag := mul_le_mul_of_nonneg_right bound denominator.le
  dsimp [L] at mag
  dsimp [polynomial]
  nlinarith only [mag,exactc]

/-- An exact upper endpoint, rounded upward after checking the integer polynomial sign. -/
theorem endpoint (p : ℝ) (cap : p≤7/8) (hp : 0≤polynomial p) :
    p<873711769026814749802632791/1000000000000000000000000000 := by
  let b : ℝ := 873711769026814749802632791/1000000000000000000000000000
  change p<b
  by_contra! large
  have low : (873:ℝ)/1000≤b := by norm_num [b]
  have pos : 0≤b := by norm_num [b]
  have ppos : 0≤p := pos.trans large
  have bc : b≤7/8 := large.trans cap
  have p2 := mul_le_mul cap cap ppos (by norm_num : (0:ℝ)≤7/8)
  have pb := mul_le_mul cap bc pos (by norm_num : (0:ℝ)≤7/8)
  have b2 := mul_le_mul bc bc pos (by norm_num : (0:ℝ)≤7/8)
  have slope : 2230063877-5799946689*(p+b)+3237343200*(p^2+p*b+b^2)≤0 := by
    nlinarith only [p2,pb,b2,large,low]
  have delta := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr large) slope
  have minus : polynomial b < 0 := by norm_num [polynomial,b]
  dsimp [polynomial] at hp minus
  nlinarith only [delta,hp,minus]

end
end FleetHelpers.RankEightMarkedBound
