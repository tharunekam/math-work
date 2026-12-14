import Mathlib

namespace Erdos552

theorem resolvent_majorant_identity (a b t x : ℝ) :
    (a-b*x)*((a-b*t)*(a-b)+b*(a-b)*(x-t)+b^2*(x-t)^2)
      -(a-b*t)^2*(a-b) = b^3*(1-x)*(x-t)^2 := by
  ring

theorem resolvent_majorant (a b t x : ℝ)
    (hab : 0 < a-b) (hb : 0 ≤ b) (ht : t ≤ 1) (hx : x ≤ 1) :
    1/(a-b*x) ≤
      ((a-b*t)*(a-b)+b*(a-b)*(x-t)+b^2*(x-t)^2)/
        ((a-b*t)^2*(a-b)) := by
  have hdt : 0 < a-b*t := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ht)]
  have hdx : 0 < a-b*x := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hx)]
  have hd : 0 < (a-b*t)^2*(a-b) := mul_pos (pow_pos hdt 2) hab
  apply (div_le_div_iff₀ hdx hd).2
  have hid := resolvent_majorant_identity a b t x
  have hr : 0 ≤ b^3*(1-x)*(x-t)^2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hb 3) (sub_nonneg.mpr hx)) (sq_nonneg _)
  nlinarith

theorem resolvent_two_point_moments (p : ℝ) :
    let q := p*(1-p)
    let w := p^2/(1-q)
    q+w*(1-q)=p ∧ q^2+w*(1-q^2)=p^2*(2-p) := by
  dsimp
  have hd : 0 < 1-p*(1-p) := by nlinarith [sq_nonneg (p-1/2)]
  constructor <;> field_simp [ne_of_gt hd] <;> ring

theorem resolvent_endpoint_weight (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2) :
    0 ≤ p^2/(1-p*(1-p)) ∧ p^2/(1-p*(1-p)) ≤ 1/3 := by
  have hd : 0 < 1-p*(1-p) := by nlinarith [sq_nonneg (p-1/2)]
  constructor
  · exact div_nonneg (sq_nonneg _) hd.le
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (show 0 ≤ 1/2-p by linarith) (show 0 ≤ 2*p+2 by linarith)]

theorem resolvent_pair_budget (p w fq f0 f1 : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2) (hw0 : 0 ≤ w) (hw1 : w ≤ 1/3)
    (hfq : fq ≤ f0) (hf0 : 0 ≤ f0) (hf1 : f0 ≤ f1) :
    p*((1-w)*fq+w*f1) ≤ f0/3+f1/6 := by
  have h1 : (1-w)*fq+w*f1 ≤ (1-w)*f0+w*f1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-w by linarith) (sub_nonneg.mpr hfq)]
  have h2 : (1-w)*f0+w*f1 ≤ (2/3)*f0+f1/3 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/3-w by linarith) (sub_nonneg.mpr hf1)]
  have h3 : 0 ≤ (2/3)*f0+f1/3 := by linarith
  calc
    _ ≤ p*((2/3)*f0+f1/3) := mul_le_mul_of_nonneg_left (h1.trans h2) hp0
    _ ≤ (1/2)*((2/3)*f0+f1/3) := mul_le_mul_of_nonneg_right hp1 h3
    _ = _ := by ring

theorem resolvent_product_budget (τ K R K0 R0 : ℝ)
    (hτ : τ^2 ≤ K*R) (hK0 : 0 ≤ K) (hR0 : 0 ≤ R)
    (hK : K ≤ K0) (hR : R ≤ R0) :
    τ^2 ≤ K0*R0 := by
  exact hτ.trans ((mul_le_mul_of_nonneg_right hK hR0).trans
    (mul_le_mul_of_nonneg_left hR (hK0.trans hK)))

theorem resolvent_near_49 (τ K R : ℝ)
    (hτ : τ^2 ≤ K*R) (hK0 : 0 ≤ K) (hR0 : 0 ≤ R)
    (hK : K ≤ 18/25) (hR : R ≤ 1/50+(42/341)/3+(42/41)/6) :
    τ < 41/100 := by
  have h := resolvent_product_budget τ K R _ _ hτ hK0 hR0 hK hR
  norm_num at h
  by_contra! hh
  nlinarith [mul_nonneg (show 0 ≤ τ-41/100 by linarith)
    (show 0 ≤ τ+41/100 by linarith)]

theorem resolvent_near_499 (τ K R : ℝ)
    (hτ : τ^2 ≤ K*R) (hK0 : 0 ≤ K) (hR0 : 0 ≤ R)
    (hK : K ≤ 69/125) (hR : R ≤ 1/500+(51/988)/3+(102/101)/6) :
    τ < 161/500 := by
  have h := resolvent_product_budget τ K R _ _ hτ hK0 hR0 hK hR
  norm_num at h
  by_contra! hh
  nlinarith [mul_nonneg (show 0 ≤ τ-161/500 by linarith)
    (show 0 ≤ τ+161/500 by linarith)]

theorem resolvent_near_4999 (τ K R : ℝ)
    (hτ : τ^2 ≤ K*R) (hK0 : 0 ≤ K) (hR0 : 0 ≤ R)
    (hK : K ≤ 2551/5000) (hR : R ≤ 1/5000+(202/7701)/3+(202/201)/6) :
    τ < 301/1000 := by
  have h := resolvent_product_budget τ K R _ _ hτ hK0 hR0 hK hR
  norm_num at h
  by_contra! hh
  nlinarith [mul_nonneg (show 0 ≤ τ-301/1000 by linarith)
    (show 0 ≤ τ+301/1000 by linarith)]

end Erdos552

#print axioms Erdos552.resolvent_majorant_identity
#print axioms Erdos552.resolvent_majorant
#print axioms Erdos552.resolvent_two_point_moments
#print axioms Erdos552.resolvent_endpoint_weight
#print axioms Erdos552.resolvent_pair_budget
#print axioms Erdos552.resolvent_product_budget
#print axioms Erdos552.resolvent_near_49
#print axioms Erdos552.resolvent_near_499
#print axioms Erdos552.resolvent_near_4999
