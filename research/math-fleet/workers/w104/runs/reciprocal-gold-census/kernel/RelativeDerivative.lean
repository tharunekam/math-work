import Init

namespace MathFleet.W104.RelativeDerivative
open Lean.Grind

variable {R : Type} [CommRing R] [IsCharP R 2]

theorem trace_factor (x X h H : R) :
    ((x+1)*H+x*h)+((X+1)*H+X*h)=(x+X)*(h+H) := by grind

theorem reciprocal_gold_one (x z : R) :
    (x^2+x)*(z^2+z)+x+z+1=(x*z+x+1)*(x*z+z+1) := by grind

theorem two_successors (x z v : R) :
    (x+z+1)*(v^2+v)+(v+z+1)*(x^2+x)
      = (v+x)*((x+z+1)*v+(x+1)*(z+1)) := by grind

theorem three_vertex_symmetry {x z w : R} (h : w*(x+z+1)=(x+1)*(z+1)) :
    x*(z+w+1)=(z+1)*(w+1) := by grind

theorem cubic_output_norm {x z w : R} (h : w*(x+z+1)=(x+1)*(z+1)) :
    (x*z*w)*(x+z+1)=(x^2+x)*(z^2+z) := by
  calc
    _ = (x*z)*(w*(x+z+1)) := by grind
    _ = (x*z)*((x+1)*(z+1)) := congrArg ((x*z)*·) h
    _ = _ := by grind

theorem midpoint_norm_reconstruction {v C A b B : R} (hv : v=(C+1)^2)
    (ha : v^2*A=C^2*(B^2+b)+(b^2+b)) :
    v^2*A+b^2+b*v=C^2*B^2 := by
  rw [ha,hv]
  grind

theorem denominator_away {n u t : R} (h : n*u=t*(n+u)) (hpos : t*t≠0) :
    u+t≠0 := by
  intro hzero
  have hu : u=t := by grind
  rw [hu] at h
  apply hpos
  grind

#print axioms trace_factor
#print axioms reciprocal_gold_one
#print axioms two_successors
#print axioms three_vertex_symmetry
#print axioms cubic_output_norm
#print axioms midpoint_norm_reconstruction
#print axioms denominator_away
end MathFleet.W104.RelativeDerivative
