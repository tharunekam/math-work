import Mathlib

namespace W32TwoBlock

-- Scalar coordinate identities for the ordinary Gaussian argument.
-- Research-only: not a proof of Erdos661.erdos_661.

theorem norm_product (a b x y : ℤ) :
    (a*x-b*y)^2+(a*y+b*x)^2 = (a^2+b^2)*(x^2+y^2) := by
  ring

theorem two_block_label (a b x y u v : ℤ) :
    (a*x-b*y+a*u+b*v)^2+(a*y+b*x+a*v-b*u)^2 =
      (a^2+b^2)*(x^2+y^2+u^2+v^2) +
      2*((a^2-b^2)*(x*u+y*v)-2*a*b*(y*u-x*v)) := by
  ring

theorem norm_pair_product (x y u v : ℤ) :
    (x*u+y*v)^2+(y*u-x*v)^2 = (x^2+y^2)*(u^2+v^2) := by
  ring

theorem same_sum_product (x y u v : ℤ)
    (hs : x+y=u+v) (hp : x*y=u*v) : x=u ∨ x=v := by
  have h : (x-u)*(x-v)=0 := by nlinarith [congrArg (fun z : ℤ => x*z) hs]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem even_norm_reduction (x y : ℤ) :
    (x+y)^2+(x-y)^2=2*(x^2+y^2) := by
  ring

theorem double_coordinates (x y : ℤ) :
    (2*x)^2+(2*y)^2=4*(x^2+y^2) := by
  ring

end W32TwoBlock

#print axioms W32TwoBlock.norm_product
#print axioms W32TwoBlock.two_block_label
#print axioms W32TwoBlock.norm_pair_product
#print axioms W32TwoBlock.same_sum_product
#print axioms W32TwoBlock.even_norm_reduction
#print axioms W32TwoBlock.double_coordinates
