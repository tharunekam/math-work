prelude
import Init.Omega
import Init.Data.Int.Basic

namespace FleetHelpers.BinaryCubic

def bin (a b c d x y : Int) : Int :=
  a*x*x*x+(b+b+b)*x*x*y+(c+c+c)*x*y*y+d*y*y*y

theorem shift (a b c d x y : Int) :
    bin a b c d (x+y) y = bin a (a+b) (a+b+b+c) (a+b+b+b+c+c+c+d) x y := by
  unfold bin
  simp only [Int.mul_add,Int.mul_comm,Int.mul_left_comm]
  omega

theorem reverse (a b c d x y : Int) : bin a b c d x y = bin d c b a y x := by
  unfold bin
  simp only [Int.mul_comm,Int.mul_left_comm]
  omega

private theorem all_nonnegative (a b c d x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ bin a b c d x y := by
  have h₁ := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hx) hx) hx
  have h₂ := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ b+b+b by omega) hx) hx) hy
  have h₃ := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ c+c+c by omega) hx) hy) hy
  have h₄ := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hd hy) hy) hy
  unfold bin
  omega

theorem certificate (a b c d x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : 0 ≤ a+b) (hdc : 0 ≤ d+c)
    (habc : 0 ≤ a+b+b+c) (hdcb : 0 ≤ d+c+c+b)
    (habcd : 0 ≤ a+b+b+b+c+c+c+d) : 0 ≤ bin a b c d x y := by
  by_cases h : y ≤ x
  · have hs := shift a b c d (x-y) y
    rw [show x-y+y=x by omega] at hs
    rw [hs]
    exact all_nonnegative _ _ _ _ _ _ ha hab habc habcd (by omega) hy
  · rw [reverse]
    have hs := shift d c b a (y-x) x
    rw [show y-x+x=y by omega] at hs
    rw [hs]
    exact all_nonnegative _ _ _ _ _ _ hd hdc hdcb (by omega) (by omega) hx

end FleetHelpers.BinaryCubic

#print axioms FleetHelpers.BinaryCubic.certificate
