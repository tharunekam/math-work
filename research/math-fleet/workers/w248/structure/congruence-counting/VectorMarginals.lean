import Lean

open Lean Grind

namespace MO515077.VectorMarginals

structure Matrix where
  a : Int
  b : Int
  c : Int
  d : Int

def det (x : Matrix) := x.a*x.d-x.b*x.c

def tr (x : Matrix) := x.a+x.d

def pair (x y : Matrix) := x.a*y.a+x.b*y.c+x.c*y.b+x.d*y.d

def nil (a b : Int) : Matrix := ⟨-a*b,a*a,-b*b,a*b⟩

theorem null_direction (a b : Int) :
    tr (nil a b) = 0 ∧ det (nil a b) = 0 ∧
    (nil a b).a*a+(nil a b).b*b = 0 ∧
    (nil a b).c*a+(nil a b).d*b = 0 := by
  simp only [tr,det,nil]
  grind

def detThree (a b c d e f g h i : Int) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem three_null_lines (a b c d e f : Int) :
    detThree (a*a) (a*b) (b*b) (c*c) (c*d) (d*d) (e*e) (e*f) (f*f) =
      (a*d-b*c)*(a*f-b*e)*(c*f-d*e) := by
  unfold detThree
  grind

theorem det_identity_line (t : Int) (x : Matrix) :
    det ⟨1+t*x.a,t*x.b,t*x.c,1+t*x.d⟩ = 1+t*tr x+t*t*det x := by
  rcases x with ⟨a,b,c,d⟩
  simp only [tr,det]
  grind

theorem tangent_polar (a b c x y z : Int) :
    det ⟨a-x,b-y,c-z,-a+x⟩ =
      det ⟨a,b,c,-a⟩ + det ⟨x,y,z,-x⟩ + 2*a*x+b*z+c*y := by
  unfold det
  grind

theorem same_image_forces_trace (x y : Matrix) :
    det ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩ =
      det x + det y - pair ⟨x.d,-x.b,-x.c,x.a⟩ y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [det,pair]
  grind

#print axioms null_direction
#print axioms three_null_lines
#print axioms det_identity_line
#print axioms tangent_polar
#print axioms same_image_forces_trace

end MO515077.VectorMarginals
