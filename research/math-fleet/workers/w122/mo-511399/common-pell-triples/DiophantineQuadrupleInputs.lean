import Mathlib

namespace W122.DiophantineQuadruple

def mid (m : ℕ) : ℕ := 4 * (m + 1)
def lastCoeff (m : ℕ) : ℕ := 16 * (m + 1)^3 + 8 * (m + 1)^2 + m
def firstMark (m : ℕ) : ℕ := m + 2
def secondMark (m : ℕ) : ℕ := 4 * (m + 1) * (2 * m + 1) * (2 * m + 3)
def crossRoot (m : ℕ) : ℕ := 4 * (m + 1)^2 + 2 * m + 1

theorem first_mark_factors (m : ℕ) :
    1 + m * firstMark m = (m + 1)^2 ∧
    1 + mid m * firstMark m = (2 * m + 3)^2 ∧
    1 + lastCoeff m * firstMark m = (firstMark m + crossRoot m)^2 := by
  simp only [mid, lastCoeff, firstMark, crossRoot]
  constructor
  · ring
  constructor <;> ring

theorem second_mark_factors (m : ℕ) :
    1 + m * secondMark m = (4 * m^2 + 6 * m + 1)^2 ∧
    1 + mid m * secondMark m = (8 * m^2 + 16 * m + 7)^2 ∧
    1 + lastCoeff m * secondMark m = (secondMark m + crossRoot m)^2 := by
  simp only [mid, lastCoeff, secondMark, crossRoot]
  constructor
  · ring
  constructor <;> ring

theorem unit_mark (n : ℕ) :
    let m := n^2 + 3*n + 1
    (1 + m) * (1 + mid m) * (1 + lastCoeff m) =
      ((m+1) * (4*(m+1)+1) * (2*n+3))^2 := by
  dsimp [mid, lastCoeff]
  ring

theorem regular_extension (a u r : ℤ) (h : r^2 = a*u+1) :
    let b := a+u+2*r
    let v := 4*r*(a+r)*(u+r)
    let w := 2*r*(r+u)-1
    1+u*v=w^2 ∧ 1+a*b=(a+r)^2 ∧ 1+u*b=(u+r)^2 := by
  dsimp
  constructor
  · linear_combination (-(4*r*(r+u))) * h
  constructor <;> linear_combination -h

theorem regular_quotient (a u r e : ℤ) (h : r^2 = a*u+1) (he : e^2=1) :
    let b := a+u+2*r
    let v := 4*r*(a+r)*(u+r)
    let w := 2*r*(r+u)-1
    let c := u+v+2*e*w
    (a+r-e)*(c-a-b) = 2*a*b*w := by
  dsimp
  linear_combination 2*(2*r*(r+u)-1)*h - 2*(2*r*(r+u)-1)*he

end W122.DiophantineQuadruple
