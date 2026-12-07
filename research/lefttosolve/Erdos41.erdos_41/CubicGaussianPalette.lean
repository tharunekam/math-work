module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Data.Int.Order
public import Init.Data.Int.Pow

@[expose] public section
namespace Erdos41.CubicGaussianPalette

/-- The worst orientation of a triple of cubic Gauss periods still
forces at least 14/3 times the fourth scale even after an arbitrary shift. -/
theorem shifted_fourth (u v : Int) :
    14*v^4 ≤ 3*(u^4+12*u^2*v^2-8*u*v^3+6*v^4) := by
  have id : 3*(u^4+12*u^2*v^2-8*u*v^3+6*v^4)=
      14*v^4+3*(u^2)^2+(2*v*(3*u-v))^2 := by grind
  rw [id]
  have a := Int.sq_nonneg (u^2)
  have b := Int.sq_nonneg (2*v*(3*u-v))
  omega

end Erdos41.CubicGaussianPalette
#print axioms Erdos41.CubicGaussianPalette.shifted_fourth
