module
prelude
public import Init.Grind
public section
namespace Erdos132.TwoAnchorGram
open Lean.Grind
variable {R : Type} [CommRing R]

@[expose] def dot (x y : R × R) : R := x.1*y.1+x.2*y.2
@[expose] def normSq (x : R × R) : R := dot x x
@[expose] def area (u v : R × R) : R := normSq u*normSq v-(dot u v)^2

/-- Adjugate identity on two anchor directions. No inverses or inequalities
are needed for the determinant identity itself. -/
theorem mixed (u v x y : R × R) :
    area u v*dot x y =
    (normSq v*dot u x-dot u v*dot v x)*dot u y+
    (normSq u*dot v x-dot u v*dot u x)*dot v y := by
  unfold area normSq dot
  grind

/-- Test whether the squared radius supplied with two planar coordinates
agrees with those coordinates. -/
theorem radius (u v x : R × R) (A C T U V X : R)
    (a : normSq u=A) (c : normSq v=C) (t : 2*dot u v=T)
    (s : 2*dot u x=U) (r : 2*dot v x=V) (q : normSq x=X) :
    (4*A*C-T^2)*X = C*U^2-T*U*V+A*V^2 := by
  rw [←a,←c,←t,←s,←r,←q]
  unfold normSq dot
  grind

/-- The integral numerator of the squared distance to any fourth pin. -/
theorem squared_distance (u v x y : R × R) (A C T U V W Z X Y XY : R)
    (a : normSq u=A) (c : normSq v=C) (t : 2*dot u v=T)
    (s : 2*dot u x=U) (r : 2*dot v x=V) (w : 2*dot u y=W) (z : 2*dot v y=Z)
    (e : normSq x=X) (f : normSq y=Y) (g : normSq x+normSq y-2*dot x y=XY) :
    (4*A*C-T^2)*(X+Y-XY)=(2*C*U-T*V)*W+(2*A*V-T*U)*Z := by
  rw [←a,←c,←t,←s,←r,←w,←z,←e,←f,←g]
  unfold normSq dot
  grind

end Erdos132.TwoAnchorGram
#print axioms Erdos132.TwoAnchorGram.mixed
#print axioms Erdos132.TwoAnchorGram.radius
#print axioms Erdos132.TwoAnchorGram.squared_distance
