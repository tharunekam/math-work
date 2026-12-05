module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.GrindInstances.Ring.Nat
public import Init.Data.Int.Order
public import Init.Omega

@[expose] public section
namespace Erdos41.CubicWindowKernel

private theorem difference_factor (x y : Int) :
    y^3-x^3 = (x*x+x*y+y*y)*(y-x) := by grind

/-- The derivative bounds for the cubic on a whole positive integer band,
without a real root, a division, or a differentiability hypothesis. -/
theorem cubic_difference_bounds {L x y U : Int}
    (hL : 0 ≤ L) (hx : L ≤ x) (hxy : x ≤ y) (hy : y ≤ U) :
    (3*(L*L))*(y-x) ≤ y^3-x^3 ∧ y^3-x^3 ≤ (3*(U*U))*(y-x) := by
  have hxx := Int.mul_le_mul hx hx hL (by omega)
  have hxy' := Int.mul_le_mul hx (show L ≤ y by omega) hL (by omega)
  have hyy := Int.mul_le_mul (show L ≤ y by omega) (show L ≤ y by omega) hL (by omega)
  have kxx := Int.mul_le_mul (show x ≤ U by omega) (show x ≤ U by omega) (by omega) (by omega)
  have kxy := Int.mul_le_mul (show x ≤ U by omega) hy (by omega) (by omega)
  have kyy := Int.mul_le_mul hy hy (by omega) (by omega)
  rw [difference_factor]
  exact ⟨Int.mul_le_mul_of_nonneg_right (by omega) (by omega),
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)⟩

/-- A dyadic grid witness near the positive cube root stays within the
signed-value budget when each of the three enumerated values is perturbed. -/
theorem signed_bound (a E W H i j k fi fj fk : Int) (ha : 0 ≤ a)
    (hi : -E ≤ fi-a*i^3 ∧ fi-a*i^3 ≤ E)
    (hj : -E ≤ fj-a*j^3 ∧ fj-a*j^3 ≤ E)
    (hk : -E ≤ fk-a*k^3 ∧ fk-a*k^3 ≤ E)
    (order : 0 ≤ k^3-i^3-j^3) (width : a*(k^3-i^3-j^3) ≤ W)
    (budget : W+3*E ≤ H) : -H ≤ fi+fj-fk ∧ fi+fj-fk ≤ H := by
  have nonnegative := Int.mul_nonneg ha order
  simp only [Int.mul_sub] at width nonnegative
  omega

private theorem loss_factor (exceptional size weight : Nat) :
    1024*(4*exceptional*(size*weight)) = (4096*exceptional)*(size*weight) := by grind

/-- With at most one exceptional rank per 4096 units of the window, the
incidence estimate loses at most one half of the proved lower witness count. -/
theorem exception_budget (size weight total removed exceptional : Nat)
    (initial : size*(size*weight) ≤ 512*total)
    (incidence : removed ≤ 4*exceptional*(size*weight))
    (few : 4096*exceptional ≤ size) :
    size*(size*weight) ≤ 1024*(total-removed) := by
  have lost := Nat.mul_le_mul_left 1024 incidence
  rw [loss_factor] at lost
  have capacity := Nat.mul_le_mul_right (size*weight) few
  omega

end Erdos41.CubicWindowKernel
#print axioms Erdos41.CubicWindowKernel.cubic_difference_bounds
#print axioms Erdos41.CubicWindowKernel.signed_bound
#print axioms Erdos41.CubicWindowKernel.exception_budget
