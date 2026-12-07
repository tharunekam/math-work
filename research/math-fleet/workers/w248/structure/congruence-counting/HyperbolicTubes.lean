import Lean
open Lean Grind

namespace MO515077.HyperbolicTubes

structure Matrix where
  a : Int
  b : Int
  c : Int
  d : Int

def mul (x y : Matrix) : Matrix := ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,
    x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def adj (x : Matrix) : Matrix := ⟨x.d,-x.b,-x.c,x.a⟩
def tr (x : Matrix) : Int := x.a+x.d
def det (x : Matrix) : Int := x.a*x.d-x.b*x.c

/-- Polynomial Fricke identity before specializing either determinant to one. -/
theorem fricke (x y : Matrix) :
    tr (mul (mul (mul x y) (adj x)) (adj y)) =
    tr x*tr x*det y + tr y*tr y*det x + tr (mul x y)*tr (mul x y) -
    tr x*tr y*tr (mul x y) - 2*det x*det y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [mul,adj,tr,det]
  grind

theorem discriminant_square (t l z : Int) :
    (2*z-t*l)*(2*z-t*l) =
    4*(t*t+l*l+z*z-t*l*z-4)+(t*t-4)*(l*l-4) := by grind

def norm (t x y : Int) := x*x+y*y-t*x*y

/-- Two traces and the determinant give this nondegenerate affine conic
whenever the marked axis trace has square different from four. -/
theorem companion_conic (t a b c d : Int) :
    norm t d c - (a+d)*d+(b-c+t*d)*c+(a*d-b*c)=0 := by
  unfold norm
  grind

/-- Integral square completion, valid without division in a residue ring. -/
theorem conic_shift (t x y a b : Int) :
    norm t ((4-t*t)*x+2*a+t*b) ((4-t*t)*y+t*a+2*b) =
    (4-t*t)*(4-t*t)*(norm t x y+a*x+b*y) + norm t (2*a+t*b) (t*a+2*b) := by
  unfold norm
  grind

/-- Switching just one eigenline orientation complements the trace invariant. -/
theorem trace_switch (x y : Matrix) :
    tr (mul x y) + tr (mul x (adj y)) = tr x * tr y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [tr,mul,adj]
  grind

/-- The determinant norm on the full centralizer of the trace-three axis. -/
theorem companion_centralizer_norm (a b : Int) :
    det ⟨a,-b,b,a+3*b⟩ = a*a+3*a*b+b*b := by
  unfold det
  grind

#print axioms trace_switch
#print axioms companion_centralizer_norm
#print axioms fricke
#print axioms discriminant_square
#print axioms companion_conic
#print axioms conic_shift

end MO515077.HyperbolicTubes
