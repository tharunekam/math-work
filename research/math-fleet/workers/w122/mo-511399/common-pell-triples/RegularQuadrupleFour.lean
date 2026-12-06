import Mathlib

namespace W122.RegularQuadrupleFour

def parameter (j : ℤ) : ℤ := 1944*j^2 + 912*j + 106
def a (j : ℤ) : ℤ := 729*j^2 + 342*j + 40
def b (j : ℤ) : ℤ := 1296*j^2 + 608*j + 71
def regular (u : ℤ) : ℤ := 96*u+8
def upper (u : ℤ) : ℤ := 4*(3*u+1)*(12*u+7)*(4*u+1)
def w (u : ℤ) : ℤ := (2*u+1)*(12*u+1)
def c (j : ℤ) : ℤ := a j+b j+a j*b j*regular (parameter j)
def product (j x : ℤ) : ℤ := (1+a j*x)*(1+b j*x)*(1+c j*x)

theorem fixed_nine (j : ℤ) :
    product j 9 = (4*a j*(81*j+19)*(24*parameter j+7))^2 := by
  dsimp [product, a, b, c, regular, parameter]
  ring

theorem lower_mark (j : ℤ) :
    let u := parameter j
    product j (24*u) = ((3*u+1)*(4*u+1)*(u+w u))^2 := by
  dsimp [product, a, b, c, regular, parameter, w]
  ring

theorem regular_mark (j : ℤ) :
    let R := regular (parameter j)
    product j R = ((1+a j*R)*(1+b j*R))^2 := by
  dsimp [product, c]
  ring

theorem upper_mark (j : ℤ) :
    let u := parameter j
    product j (24*upper u) =
      ((72*u^2+66*u+13)*(96*u^2+80*u+15)*(upper u+w u))^2 := by
  dsimp [product, a, b, c, regular, parameter, upper, w]
  ring

theorem admissible_parameters (j : ℤ) :
    106 ≤ parameter j ∧ 0 < a j ∧ a j < b j := by
  dsimp [parameter, a, b]
  by_cases h : 0 ≤ j
  · constructor
    · nlinarith [sq_nonneg j]
    constructor <;> nlinarith [sq_nonneg j]
  · have hj : j ≤ -1 := by omega
    have hprod : 0 ≤ (-j)*(-j-1) := mul_nonneg (by omega) (by omega)
    constructor
    · nlinarith
    constructor <;> nlinarith

theorem distinct_inputs (j : ℤ) :
    let u := parameter j
    0 < (9 : ℤ) ∧ 9 < 24*u ∧ 24*u < regular u ∧ regular u < 24*upper u := by
  dsimp only
  have h := (admissible_parameters j).1
  have hp : 0 ≤ parameter j := by omega
  have hs := sq_nonneg (parameter j)
  have hc := pow_nonneg hp 3
  dsimp [regular, upper]
  constructor
  · decide
  constructor
  · omega
  constructor
  · omega
  · nlinarith

theorem ordered_coefficients (j : ℤ) : 0 < a j ∧ a j < b j ∧ b j < c j := by
  obtain ⟨hu, ha, hab⟩ := admissible_parameters j
  have hb : 0 < b j := by omega
  have hr : 0 < regular (parameter j) := by unfold regular; omega
  have hm : 0 < a j * b j * regular (parameter j) := mul_pos (mul_pos ha hb) hr
  exact ⟨ha, hab, by unfold c; omega⟩

end W122.RegularQuadrupleFour
