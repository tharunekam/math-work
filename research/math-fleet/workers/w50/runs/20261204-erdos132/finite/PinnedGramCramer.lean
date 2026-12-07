import Init.Grind

namespace Erdos132.PinnedGramCramer
open Lean.Grind
variable {R : Type} [CommRing R]

def det3 (a b c d e f g h i : R) : R :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def wedge (x y u v : R) : R := x*v-y*u

/-- The Veronese determinant is nonzero for three nonparallel directions,
with no assumption on their lengths. -/
theorem veronese (x y u v w z : R) :
    det3 (x^2) (x*y) (y^2) (u^2) (u*v) (v^2) (w^2) (w*z) (z^2) =
      wedge x y u v*wedge x y w z*wedge u v w z := by
  unfold det3 wedge
  grind

/-- Three sample equations recover all coefficient products, using only
polynomial identities in a commutative ring. No division occurs. -/
theorem cramer (a b c d e f g h i p q r k : R)
    (one : p*a+q*b+r*c=k) (two : p*d+q*e+r*f=k) (three : p*g+q*h+r*i=k) :
    det3 a b c d e f g h i*p=k*det3 1 b c 1 e f 1 h i ∧
    det3 a b c d e f g h i*q=k*det3 a 1 c d 1 f g 1 i ∧
    det3 a b c d e f g h i*r=k*det3 a b 1 d e 1 g h 1 := by
  have left : det3 a b c d e f g h i*p =
      det3 (p*a+q*b+r*c) b c (p*d+q*e+r*f) e f (p*g+q*h+r*i) h i := by
    unfold det3
    grind
  have middle : det3 a b c d e f g h i*q =
      det3 a (p*a+q*b+r*c) c d (p*d+q*e+r*f) f g (p*g+q*h+r*i) i := by
    unfold det3
    grind
  have right : det3 a b c d e f g h i*r =
      det3 a b (p*a+q*b+r*c) d e (p*d+q*e+r*f) g h (p*g+q*h+r*i) := by
    unfold det3
    grind
  rw [one,two,three] at left middle right
  refine ⟨left.trans ?_,middle.trans ?_,right.trans ?_⟩ <;> unfold det3 <;> grind

/-- For three vectors of the same Gram energy, every coefficient divided by
that energy is fixed by the six coordinates alone over a pencil of forms. -/
theorem pinned (x y u v w z p q r k : R)
    (one : p*x^2+q*(x*y)+r*y^2=k) (two : p*u^2+q*(u*v)+r*v^2=k)
    (three : p*w^2+q*(w*z)+r*z^2=k) :
    (wedge x y u v*wedge x y w z*wedge u v w z)*p=
      k*det3 1 (x*y) (y^2) 1 (u*v) (v^2) 1 (w*z) (z^2) ∧
    (wedge x y u v*wedge x y w z*wedge u v w z)*q=
      k*det3 (x^2) 1 (y^2) (u^2) 1 (v^2) (w^2) 1 (z^2) ∧
    (wedge x y u v*wedge x y w z*wedge u v w z)*r=
      k*det3 (x^2) (x*y) 1 (u^2) (u*v) 1 (w^2) (w*z) 1 := by
  rw [← veronese x y u v w z]
  exact cramer _ _ _ _ _ _ _ _ _ p q r k one two three

end Erdos132.PinnedGramCramer

#print axioms Erdos132.PinnedGramCramer.veronese
#print axioms Erdos132.PinnedGramCramer.cramer
#print axioms Erdos132.PinnedGramCramer.pinned
