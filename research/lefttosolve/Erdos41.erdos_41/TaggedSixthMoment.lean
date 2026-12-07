module
prelude
public import Init.Grind
public import Init.Data.Int.Order

@[expose] public section
namespace Erdos41.TaggedSixthMoment

/-- The circular Gaussian sixth-moment polynomial, including the input defect.
Here a is the squared signal multiplier and b is the independent noise variance. -/
theorem transfer (a b e : Int) :
    (6-e)*a^3 + 18*b*a^2 + 18*b^2*a + 6*b^3 =
      6*(a+b)^3 - e*a^3 := by
  grind

/-- The four masses of a three-fold Bernoulli convolution, squared and summed. -/
theorem bernoulli_collision (u v : Int) :
    (u^3)^2 + (3*u^2*v)^2 + (3*u*v^2)^2 + (v^3)^2 +
      2*u*v*(3*u^4 + 3*u^3*v + 10*u^2*v^2 + 3*u*v^3 + 3*v^4) = (u+v)^6 := by
  grind

theorem rational_radical : 4^6 * 25^5 < (132:Nat)^5 := by decide +kernel
theorem rational_gap : (157:Nat)^5 < 14 * 3^6 * 25^5 := by decide +kernel

end Erdos41.TaggedSixthMoment
#print axioms Erdos41.TaggedSixthMoment.transfer
#print axioms Erdos41.TaggedSixthMoment.bernoulli_collision
#print axioms Erdos41.TaggedSixthMoment.rational_radical
#print axioms Erdos41.TaggedSixthMoment.rational_gap
