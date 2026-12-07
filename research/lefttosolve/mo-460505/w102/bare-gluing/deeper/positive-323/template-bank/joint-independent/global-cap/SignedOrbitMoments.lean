import Init

namespace W102.SignedOrbitMoments

abbrev T := Fin 3

/-- Values of two linear tests at the base point and in the fibre direction. -/
def sixQuadratic (p q a b : T) : T :=
  p*q + (p+a)*(q+b) + (p+2*a)*(q+2*b) +
  (2*p)*(2*q) + (2*p+a)*(2*q+b) + (2*p+2*a)*(2*q+2*b)

def sixLinear (p a : T) : T :=
  p + (p+a) + (p+2*a) + 2*p + (2*p+a) + (2*p+2*a)

theorem linear_fibre_moment : ∀ p a : T, sixLinear p a = 0 := by decide

theorem quadratic_fibre_moment : ∀ p q a b : T, sixQuadratic p q a b = a*b := by decide

structure Orbit where
  weight : T
  baseU : T
  baseV : T
  directionU : T
  directionV : T

def sourceMoment : List Orbit → T
  | [] => 0
  | o :: os => o.weight * sixQuadratic o.baseU o.baseV o.directionU o.directionV + sourceMoment os

def directionMoment : List Orbit → T
  | [] => 0
  | o :: os => o.weight * (o.directionU * o.directionV) + directionMoment os

theorem sum_over_signed_fibres (os : List Orbit) : sourceMoment os = directionMoment os := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [sourceMoment, directionMoment, quadratic_fibre_moment, ih]

end W102.SignedOrbitMoments

#print axioms W102.SignedOrbitMoments.linear_fibre_moment
#print axioms W102.SignedOrbitMoments.quadratic_fibre_moment
#print axioms W102.SignedOrbitMoments.sum_over_signed_fibres
