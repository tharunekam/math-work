import Mathlib

namespace MathFleetExactCell

/-- The ordered edge energy of ordinary mask 3384 with pivot 13. -/
noncomputable def maskCost (a b c d e f : ℝ) : ℝ :=
  2*e*f + 2*(1/2-(a+b+c+d+e+f))*d

/-- Exact twelve-term certificate on a polyhedral region. -/
theorem maskCost_bound (a b c d e f : ℝ)
    (ha : 172/3875 ≤ a) (hb : 172/3875 ≤ b)
    (hc : 47/3875 ≤ c) (hd : 422/3875 ≤ d)
    (he : 719/7750 ≤ e) (hE : e ≤ 781/7750)
    (hf : 422/3875 ≤ f) :
    maskCost a b c d e f ≤ 118582/3003125 := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have hc' := sub_nonneg.mpr hc
  have hd' := sub_nonneg.mpr hd
  have he' := sub_nonneg.mpr he
  have hE' := sub_nonneg.mpr hE
  have hf' := sub_nonneg.mpr hf
  have hcert : 0 ≤
      (844/3875)*(a-172/3875) +
      (844/3875)*(b-172/3875) +
      (844/3875)*(c-47/3875) +
      (158/3875)*(d-422/3875) +
      (63/3875)*(f-422/3875) +
      2*(a-172/3875)*(d-422/3875) +
      2*(b-172/3875)*(d-422/3875) +
      2*(c-47/3875)*(d-422/3875) +
      2*(d-422/3875)*(d-422/3875) +
      2*(d-422/3875)*(e-719/7750) +
      2*(d-422/3875)*(f-422/3875) +
      2*(781/7750-e)*(f-422/3875) := by positivity
  unfold maskCost
  nlinarith only [hcert]

theorem maskCost_lt_one_twenty_fifth (a b c d e f : ℝ)
    (ha : 172/3875 ≤ a) (hb : 172/3875 ≤ b)
    (hc : 47/3875 ≤ c) (hd : 422/3875 ≤ d)
    (he : 719/7750 ≤ e) (hE : e ≤ 781/7750)
    (hf : 422/3875 ≤ f) :
    maskCost a b c d e f < 1/25 := by
  have h := maskCost_bound a b c d e f ha hb hc hd he hE hf
  linarith only [h]

end MathFleetExactCell
