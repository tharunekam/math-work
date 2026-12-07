import FleetHelpers.BoxProductMean

namespace FleetHelpers.StationaryPairMargin
open FleetHelpers.BoxProductMean
noncomputable section

/-- Average signed coefficients on disjoint and one-common-vertex pairs over the same physical
distribution. The remaining rooted statistic may be any observable of stationary mean zero. -/
theorem polynomial {α : Type*} (M : Mean α) (c stars edges disjoint one root : α → ℝ)
    (p den a b z t u offset : ℝ) (hd : 0≤den) (ha : 0≤a)
    (majorant : 322560000000000000*p ≤ M.avg c)
    (five : 21*p^5 ≤ M.avg stars) (edge : M.avg edges=35*p)
    (pair0 : M.avg disjoint=70*p^2) (pair1 : M.avg one=315*p^2)
    (rooted : M.avg root=0)
    (columns : ∀ i,den*c i+a*stars i+b*edges i+(z+9*t)*disjoint i+(-2*t)*one i+u*root i
      ≤ den*179920412317534044+offset) :
    (den*322560000000000000+35*b)*p+70*z*p^2+21*a*p^5 ≤ den*179920412317534044+offset := by
  have h := M.mono _ _ columns
  simp only [M.add,M.scale,constant,edge,pair0,pair1,rooted,mul_zero,add_zero] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left majorant hd,mul_le_mul_of_nonneg_left five ha]

theorem monotone {a b c x y : ℝ} (ha : 0≤a) (hab : 0≤a+2*b) (hc : 0≤c)
    (hx : 0≤x) (hxy : x≤y) (hy : y≤1) :
    a*x+b*x^2+c*x^5 ≤ a*y+b*y^2+c*y^5 := by
  have hsum : 0≤a+b*(x+y) := by
    by_cases hb : 0≤b
    · exact add_nonneg ha (mul_nonneg hb (by linarith))
    · have hs : x+y≤2 := by linarith
      have h := mul_le_mul_of_nonpos_left hs (le_of_not_ge hb)
      linarith only [hab,h]
  have sq := mul_nonneg hsum (sub_nonneg.mpr hxy)
  have fifth := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 5) hc
  nlinarith only [sq,fifth]

theorem strict_cut {a b c k p q : ℝ} (ha : 0≤a) (hab : 0≤a+2*b) (hc : 0≤c)
    (hq : 0≤q) (hp : p≤1) (bound : a*p+b*p^2+c*p^5≤k)
    (test : k<a*q+b*q^2+c*q^5) : p<q := by
  by_contra! h
  exact (not_lt_of_ge ((monotone ha hab hc hq h hp).trans bound)) test

end
end FleetHelpers.StationaryPairMargin
