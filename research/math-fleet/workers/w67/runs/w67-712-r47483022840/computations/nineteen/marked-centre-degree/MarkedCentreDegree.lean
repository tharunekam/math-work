import Std.Tactic
namespace MarkedCentreDegree

/-- The variables are orbit densities scaled by one common denominator. -/
theorem weighted_sum (a b c d e f D : Int)
    (h₁ : 56*a+168*b+120*c+20*d+48*e+15*f ≤ 269*D)
    (h₂ : 56*a+224*b+224*c+56*d+128*e+56*f ≤ 476*D)
    (h₃ : 35*a+168*b+196*c+56*d+112*e+56*f ≤ 397*D)
    (h₄ : e ≤ D) (h₅ : 56*a ≤ 36*D)
    (h₆ : 84*a+288*b+252*c+56*d+72*e+28*f ≤ 483*D) :
    46*(168*a+576*b+504*c+112*d+216*e+84*f) ≤ 48160*D := by
  have q₁ := Int.mul_le_mul_of_nonneg_left h₁ (show (0 : Int) ≤ 56 by decide)
  have q₂ := Int.mul_le_mul_of_nonneg_left h₂ (show (0 : Int) ≤ 12 by decide)
  have q₃ := Int.mul_le_mul_of_nonneg_left h₃ (show (0 : Int) ≤ 24 by decide)
  have q₄ := Int.mul_le_mul_of_nonneg_left h₄ (show (0 : Int) ≤ 432 by decide)
  have q₆ := Int.mul_le_mul_of_nonneg_left h₆ (show (0 : Int) ≤ 36 by decide)
  have q := Int.add_le_add (Int.add_le_add (Int.add_le_add q₁ q₂) q₃)
    (Int.add_le_add (Int.add_le_add q₄ h₅) q₆)
  clear h₁ h₂ h₃ h₄ h₅ h₆ q₁ q₂ q₃ q₄ q₆
  omega

theorem integral_bound (E p : Int) (h : 46*(2*E+p) ≤ 48160) :
    2*E+p ≤ 1046 := by omega

theorem at_483 (p : Int) (h : 2*483+p ≤ 1046) : p ≤ 80 := by omega

theorem nineteen_marked_neighbours (p po pr : Int) (hb : 1722 = p + po + pr)
    (ho : 9*(p-1) ≤ po) (hr : 819 ≤ pr) : p ≤ 91 := by omega

end MarkedCentreDegree
