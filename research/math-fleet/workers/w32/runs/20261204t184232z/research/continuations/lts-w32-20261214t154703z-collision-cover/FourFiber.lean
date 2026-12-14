import FormalConjectures.ErdosProblems.«661»

namespace W32FourFiber

theorem four_norms (q : ℤ) :
    (2-q^2)^2-(2-q^2)*(-q^2+3*q)+(-q^2+3*q)^2 =
      (q^2-q+1)*(q^2-2*q+4) ∧
    (q^2-q+2)^2-(q^2-q+2)*q+q^2 =
      (q^2-q+1)*(q^2-2*q+4) ∧
    (q^2-2*q+2)^2-(q^2-2*q+2)*(-q)+(-q)^2 =
      (q^2-q+1)*(q^2-2*q+4) ∧
    (2-3*q)^2-(2-3*q)*(q^2-3*q)+(q^2-3*q)^2 =
      (q^2-q+1)*(q^2-2*q+4) := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem exact_valuation_determinant (q : ℤ) :
    ((q^2-q+2)-(2-q^2))*((-q)-(-q^2+3*q)) -
    (q-(-q^2+3*q))*((q^2-2*q+2)-(2-q^2)) = -3*q^3 := by ring

theorem larger_determinant (q : ℤ) :
    ((q^2-q+2)-(2-q^2))*((q^2-3*q)-(-q^2+3*q)) -
    (q-(-q^2+3*q))*((2-3*q)-(2-q^2)) = 3*(q-3)*q^3 := by ring

end W32FourFiber
