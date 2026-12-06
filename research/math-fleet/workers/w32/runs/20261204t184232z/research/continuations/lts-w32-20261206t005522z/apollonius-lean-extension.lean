import Mathlib

namespace Fleet661
open scoped BigOperators

-- The homogeneous radical-line elimination used in the exact search.
theorem apollonius_radical_line (a b c d e f g h x y : ℝ)
    (ha : a*(x^2+y^2)+b*x+c*y+d=0)
    (he : e*(x^2+y^2)+f*x+g*y+h=0) :
    (e*b-a*f)*x+(e*c-a*g)*y+(e*d-a*h)=0 := by
  linear_combination e * ha - a * he

-- Coordinates from the center/projection formula are on the radical line.
theorem apollonius_project_line (q b c l m k z : ℝ) :
    let S := l^2+m^2
    let E := 2*q*k-l*b-m*c
    l*(-b*S-l*E+m*z)+m*(-c*S-m*E-l*z)+k*(2*q*S)=0 := by
  dsimp
  ring

-- The discriminant identity verifies the exact quadratic intersection formula.
theorem apollonius_project_circle (q b c d l m k z : ℝ) :
    let S := l^2+m^2
    let E := 2*q*k-l*b-m*c
    let X := -b*S-l*E+m*z
    let Y := -c*S-m*E-l*z
    let H := 2*q*S
    q*(X^2+Y^2)+b*X*H+c*Y*H+d*H^2 =
      q*S*(z^2-((b^2+c^2-4*q*d)*S-E^2)) := by
  dsimp
  ring

-- Twice the unordered collision count is at least twice occupancy minus two.
theorem apollonius_bin_count (m : ℕ) :
    2*m ≤ 2 + m*(m-1) := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => decide
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      nlinarith [Nat.zero_le m, Nat.zero_le (m*m)]

theorem apollonius_bin_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    2*(∑ i ∈ s, f i) ≤ 2*s.card + ∑ i ∈ s, f i*(f i-1) := by
  classical
  calc
    2*(∑ i ∈ s, f i) = ∑ i ∈ s, 2*f i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (2+f i*(f i-1)) :=
      Finset.sum_le_sum fun i _ => apollonius_bin_count (f i)
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

end Fleet661
