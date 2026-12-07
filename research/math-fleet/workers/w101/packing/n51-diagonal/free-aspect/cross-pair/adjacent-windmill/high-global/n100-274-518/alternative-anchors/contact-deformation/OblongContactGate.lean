module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

open scoped BigOperators

namespace W101.OblongContactGate

variable {I : Type*} [Fintype I]

/-- The two exterior equations remove the unknown height for any prescribed
width minus height, including either orientation of an outer oblong. -/
theorem two_axes (d b e c h gap : ℤ) (B C sign : I → ℤ)
    (horizontal : (∑ j, B j * sign j) + b*h = d*(h+gap))
    (vertical : (∑ j, C j * sign j) + e*h = c*(h+gap)) :
    (∑ j, ((e-c)*B j + (d-b)*C j) * sign j) =
      gap*((e-c)*d + (d-b)*c) := by
  calc
    _ = ∑ j, ((e-c)*(B j * sign j) + (d-b)*(C j * sign j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (e-c)*(∑ j, B j * sign j) + (d-b)*(∑ j, C j * sign j) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
      rw [eq_sub_of_add_eq horizontal, eq_sub_of_add_eq vertical]
      ring

/-- Every integral tile short side passes the exact signed divisibility test
after the unknown outer height has been eliminated. -/
theorem short_side (d b alpha h gap k : ℤ) (B row sign : I → ℤ)
    (horizontal : (∑ j, B j * sign j) + b*h = d*(h+gap))
    (tile : alpha*h + (∑ j, row j * sign j) = d*(2*k+1)) :
    2*(d-b)*d ∣ (∑ j, ((d-b)*row j + alpha*B j) * sign j) -
      ((d-b)*d + alpha*d*gap) := by
  refine ⟨k, ?_⟩
  have terms : (∑ j, ((d-b)*row j + alpha*B j) * sign j) =
      (d-b)*(∑ j, row j * sign j) + alpha*(∑ j, B j * sign j) := by
    calc
      _ = ∑ j, ((d-b)*(row j * sign j) + alpha*(B j * sign j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have tileSum : (∑ j, row j * sign j) = d*(2*k+1) - alpha*h :=
    eq_sub_of_add_eq ((add_comm _ _).trans tile)
  rw [terms, eq_sub_of_add_eq horizontal, tileSum]
  ring

end W101.OblongContactGate

#print axioms W101.OblongContactGate.two_axes
#print axioms W101.OblongContactGate.short_side
