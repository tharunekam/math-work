import Mathlib

namespace FleetHelpers.SoftPairBudget

theorem residual_product {X Y u v F : ℝ} (hX : 0 ≤ X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hF : u+v ≤ F) :
    X*Y - max X Y * F ≤ (X-u)*(Y-v) := by
  have ht : 0 ≤ max X Y := le_trans hX (le_max_left X Y)
  have h1 := mul_le_mul_of_nonneg_right (le_max_left X Y) hv
  have h2 := mul_le_mul_of_nonneg_right (le_max_right X Y) hu
  have h3 := mul_le_mul_of_nonneg_left hF ht
  nlinarith only [h1,h2,h3,mul_nonneg hu hv]

theorem soft_pair {X Y u v F a b ga gb : ℝ} (hX : 0 ≤ X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hF : u+v ≤ F)
    (hpay : (X-u)*(Y-v) ≤ ga+gb-(a+b)*F) :
    X*Y ≤ ga+gb+(max X Y-a-b)*F := by
  nlinarith only [residual_product (Y:=Y) hX hu hv hF,hpay]

theorem lower_price {X Y F a b ga gb : ℝ}
    (h : X*Y ≤ ga+gb+(max X Y-a-b)*F) (hd : 0 < max X Y-a-b) :
    (X*Y-ga-gb)/(max X Y-a-b) ≤ F := by
  apply (div_le_iff₀ hd).mpr
  nlinarith only [h]

theorem hessian_elimination {X Y F a b ga gb ia ib ra rb e : ℝ}
    (hf : 0 ≤ F) (hH : 8*F ≤ 3*e) (ha : 8*ga = 6*ia-3*ra^2)
    (hb : 8*gb = 6*ib-3*rb^2) (h : X*Y ≤ ga+gb+(max X Y-a-b)*F) :
    8*X*Y ≤ 6*(ia+ib)-3*(ra^2+rb^2)+3*max (max X Y-a-b) 0*e := by
  let z := max X Y-a-b
  have h1 := mul_le_mul_of_nonneg_right (le_max_left z 0) hf
  have h2 := mul_le_mul_of_nonneg_left hH (le_max_right z 0)
  dsimp [z] at h1 h2
  nlinarith only [h,h1,h2,ha,hb]

theorem forced_residual {m R F Y g : ℝ} (hm : 0 ≤ m)
    (hR : Y-F ≤ R) (he : g < m*(Y-F)) : ¬ m*R ≤ g := by
  have h := mul_le_mul_of_nonneg_left hR hm
  linarith

end FleetHelpers.SoftPairBudget
