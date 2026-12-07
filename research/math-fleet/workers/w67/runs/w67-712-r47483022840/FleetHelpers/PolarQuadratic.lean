prelude
import Init.Omega
import Init.Data.Nat.Basic

namespace FleetHelpers.PolarQuadratic

theorem product_sum_le_squares (x y : Nat) : x*y+y*x ≤ x*x+y*y := by
  rcases Nat.le_total x y with h | h
  · let d := y-x
    have hd : y = x+d := by dsimp [d]; omega
    rw [hd]
    simp only [Nat.mul_add,Nat.add_mul]
    omega
  · let d := x-y
    have hd : x = y+d := by dsimp [d]; omega
    rw [hd]
    simp only [Nat.mul_add,Nat.add_mul]
    omega

/-- The negative mixed term is dominated by the two diagonal terms. -/
theorem polar_quadratic (a b c x y : Nat) (determinant : c*c ≤ a*b) :
    c*(x*y+y*x) ≤ a*(x*x)+b*(y*y) := by
  by_cases pos : a = 0
  · subst a
    simp only [Nat.zero_mul,Nat.le_zero] at determinant
    cases c with
    | zero => simp
    | succ n => simp [Nat.succ_mul] at determinant
  · have hpos : 0 < a := by omega
    have step := product_sum_le_squares (a*x) (c*y)
    have scale := Nat.mul_le_mul_right (y*y) determinant
    have h : a*(c*(x*y+y*x)) ≤ a*(a*(x*x)+b*(y*y)) := by
      simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm] at step scale ⊢
      omega
    exact Nat.le_of_mul_le_mul_left h hpos

/-- The remaining seven nonnegative coefficient terms can be added freely.
The factor 3*w is the multinomial factor left after selecting one barycentric variable. -/
theorem cubic_certificate (a b c w x y remainder : Nat) (determinant : c*c ≤ a*b) :
    (3*w)*(c*(x*y+y*x)) ≤ remainder+(3*w)*(a*(x*x)+b*(y*y)) := by
  have h := Nat.mul_le_mul_left (3*w) (polar_quadratic a b c x y determinant)
  omega

/-- The ten lower polar coefficients in the repeated residual cell are
3858, 246, 864, 186, -216, 0, 1326, 432, 0, 0 in sorted multi-index order. -/
theorem residual_cell (x y z : Nat) :
    (3*z)*(216*(x*y+y*x)) ≤
      (3858*(x*x*x)+3*246*(x*x*y)+3*186*(x*y*y)+1326*(y*y*y))+
      (3*z)*(864*(x*x)+432*(y*y)) :=
  cubic_certificate 864 432 216 z x y _ (by decide)

end FleetHelpers.PolarQuadratic

#print axioms FleetHelpers.PolarQuadratic.polar_quadratic

#print axioms FleetHelpers.PolarQuadratic.cubic_certificate

#print axioms FleetHelpers.PolarQuadratic.residual_cell
