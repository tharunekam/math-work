import Init

namespace Erdos132.QuadraticPaletteAlgebra
open Lean.Grind
universe u
variable {R : Type u} [CommRing R]

/-- Coefficients of the squared norm of a moving site in a fixed Heron frame. -/
theorem frame (d h s₀ s₁ u₀ u₁ v₀ v₁ x : R) :
    (h*u₁^2+v₁^2)*x^2 + (2*h*u₀*u₁+2*v₀*v₁-4*d*h*s₁)*x +
      (h*u₀^2+v₀^2-4*d*h*s₀) =
    h*(u₀+x*u₁)^2+(v₀+x*v₁)^2-4*d*h*(s₀+x*s₁) := by grind

/-- Euclidean variance around a point splitting the segment between two anchors. -/
theorem variance (a b c d y z t : R) :
    let sq (u v : R) := (y-u)^2+(z-v)^2
    (1-t)*sq a b+t*sq c d-sq ((1-t)*a+t*c) ((1-t)*b+t*d) =
      t*(1-t)*((a-c)^2+(b-d)^2) := by
  dsimp only
  grind

/-- Expansion of the Heron determinant when one of its three squared lengths varies. -/
theorem one_side (a b c x : R) :
    2*(x*a*b+x*a*c+b*c)-(x*a)^2-b^2-c^2 =
     (-a^2)*x^2+(2*a*(b+c))*x+(2*b*c-b^2-c^2) := by grind

/-- Expansion of the Heron determinant when two of the squared lengths vary. -/
theorem two_sides (a b c x : R) :
    2*(x*a*(x*b)+x*a*c+x*b*c)-(x*a)^2-(x*b)^2-c^2 =
      (2*a*b-a^2-b^2)*x^2+(2*c*(a+b))*x+(-c^2) := by grind

def determinant (d e f s t u : R) : R :=
  let b := d+e-f
  let l := d+s-t
  let m := e+s-u
  (2*d)*(2*e)*(2*s)+2*b*l*m-(2*d)*m^2-(2*e)*l^2-(2*s)*b^2

/-- Conversion of the determinant of twice the Gram matrix into a two-coordinate identity. -/
theorem gram_frame (d e f s t u : R) :
    let b := d+e-f
    let l := d+s-t
    let m := e+s-u
    let h := 4*d*e-b^2
    4*d*h*s-h*l^2-(2*d*m-b*l)^2 =
      2*d*determinant d e f s t u := by
  dsimp only [determinant]
  grind

/-- A collinear anchor triangle with zero Heron determinant lets one read
its segment weights from squared lengths without taking square roots. -/
theorem line_variance (d e f s t u w : R) (ratio : 2*d*w=d+e-f)
    (flat : e=d*w^2) (row : 2*d*(e+s-u)-(d+e-f)*(d+s-t)=0) :
    2*d*((1-w)*s+w*t-u-w*(1-w)*d)=0 := by
  rw [← ratio,flat] at row
  grind

def area (a b c : R × R) : R :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def distanceSq (a b : R × R) : R := (a.1-b.1)^2+(a.2-b.2)^2

theorem heron_area (a b c : R × R) :
    4*distanceSq a b*distanceSq a c-
      (distanceSq a b+distanceSq a c-distanceSq b c)^2=4*(area a b c)^2 := by
  unfold area distanceSq
  grind

theorem area_split (a b c y : R × R) :
    area a b c=area a b y-area a c y+area b c y := by
  unfold area
  grind

theorem common_line (a b c y : R × R) :
    distanceSq a b*area a c y =
      ((b.1-a.1)*(c.1-a.1)+(b.2-a.2)*(c.2-a.2))*area a b y-
      ((b.1-a.1)*(y.1-a.1)+(b.2-a.2)*(y.2-a.2))*area a b c := by
  unfold area distanceSq
  grind

theorem determinant_scale (k d e f s t u : R) :
    determinant (k*d) (k*e) (k*f) (k*s) (k*t) (k*u)=
      k^3*determinant d e f s t u := by
  unfold determinant
  grind

end Erdos132.QuadraticPaletteAlgebra

#print axioms Erdos132.QuadraticPaletteAlgebra.frame
#print axioms Erdos132.QuadraticPaletteAlgebra.variance
#print axioms Erdos132.QuadraticPaletteAlgebra.one_side
#print axioms Erdos132.QuadraticPaletteAlgebra.two_sides

#print axioms Erdos132.QuadraticPaletteAlgebra.gram_frame
#print axioms Erdos132.QuadraticPaletteAlgebra.line_variance

#print axioms Erdos132.QuadraticPaletteAlgebra.heron_area
#print axioms Erdos132.QuadraticPaletteAlgebra.area_split
#print axioms Erdos132.QuadraticPaletteAlgebra.common_line
#print axioms Erdos132.QuadraticPaletteAlgebra.determinant_scale
