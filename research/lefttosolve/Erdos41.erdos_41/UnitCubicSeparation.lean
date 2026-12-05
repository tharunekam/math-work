module
prelude
public import Init

@[expose] public section
namespace Erdos41.UnitCubicSeparation

theorem beta_two_terms_margin :
    8*2099^4 = 54^2*480^4 + 495249052808 := by decide +kernel

theorem beta_six_terms_margin :
    8*76625940247^4*500^2 =
      54^2*17380147200^4*509^2 + 15299294612245530737180349864359261098562000000 := by decide +kernel

/-- Rational consequence of the six-term beta-integral separation after
raising to the fourth power and clearing positive denominators. -/
theorem greater_than_509_over_500 (p q : Nat) (hq : 0<q)
    (bound : 8*76625940247^4*q^2 ≤ 54^2*17380147200^4*p^2) :
    509*q < 500*p := by
  by_contra h
  have hle : 500*p ≤ 509*q := Nat.le_of_not_gt h
  have sq := Nat.pow_le_pow_left hle 2
  have hmul := Nat.mul_le_mul_left (54^2*17380147200^4) sq
  have hscale := Nat.mul_le_mul_right (500^2) bound
  have top : 54^2*17380147200^4*509^2 < 8*76625940247^4*500^2 := by decide +kernel
  have strict := Nat.mul_lt_mul_of_pos_right top (Nat.pow_pos hq : 0<q^2)
  simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hmul hscale strict
  omega

end Erdos41.UnitCubicSeparation
#print axioms Erdos41.UnitCubicSeparation.beta_two_terms_margin
#print axioms Erdos41.UnitCubicSeparation.beta_six_terms_margin
#print axioms Erdos41.UnitCubicSeparation.greater_than_509_over_500
