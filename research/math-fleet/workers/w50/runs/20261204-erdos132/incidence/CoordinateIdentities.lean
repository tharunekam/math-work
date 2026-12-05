module

public import Init.Grind

public section
namespace Erdos132.CoordinateIdentities

/-- The determinant identity for three equidistant sites, as a universal
polynomial identity in a commutative ring. -/
theorem three_chords {R : Type} [Lean.Grind.CommRing R] (u x y z : R) :
    (2*u)*(2*u)*(2*u) + 2*(2*u-x)*(2*u-y)*(2*u-z) -
      (2*u)*(2*u-z)^2 - (2*u)*(2*u-y)^2 - (2*u)*(2*u-x)^2 =
    2*(u*(2*(x*y+x*z+y*z)-x^2-y^2-z^2)-x*y*z) := by
  grind

/-- Polarized Cramer rule in two coordinates. -/
theorem polarized_gram {R : Type} [Lean.Grind.CommRing R]
    (b₁ b₂ c₁ c₂ p₁ p₂ z₁ z₂ : R) :
    ((b₁^2+b₂^2)*(c₁^2+c₂^2)-(b₁*c₁+b₂*c₂)^2)*(p₁*z₁+p₂*z₂) =
      (c₁^2+c₂^2)*(b₁*p₁+b₂*p₂)*(b₁*z₁+b₂*z₂) -
      (b₁*c₁+b₂*c₂)*((b₁*p₁+b₂*p₂)*(c₁*z₁+c₂*z₂) +
        (c₁*p₁+c₂*p₂)*(b₁*z₁+b₂*z₂)) +
      (b₁^2+b₂^2)*(c₁*p₁+c₂*p₂)*(c₁*z₁+c₂*z₂) := by
  grind

end Erdos132.CoordinateIdentities

#print axioms Erdos132.CoordinateIdentities.three_chords
#print axioms Erdos132.CoordinateIdentities.polarized_gram
