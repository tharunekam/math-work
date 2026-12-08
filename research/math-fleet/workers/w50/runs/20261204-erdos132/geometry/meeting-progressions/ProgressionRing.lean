import Init.Grind.Ring.Basic

namespace Erdos132.ProgressionRing

variable {K : Type} [Lean.Grind.CommRing K]

def normSq (x y : K) := x ^ 2 + y ^ 2

def spoke (x y u v : K) := (x-u)^2+(y-v)^2

theorem opposite_sum (x y u v : K) :
    spoke x y u v + spoke x y (-u) (-v) = 2 * (normSq x y + normSq u v) := by
  unfold spoke normSq
  grind

theorem directed_sum (x y u v : K) :
    normSq x y + spoke x y (2*u) (2*v) = 2*(spoke x y u v + normSq u v) := by
  unfold spoke normSq
  grind

theorem twice_projection (x y u v : K) :
    normSq x y + normSq u v - spoke x y u v = 2*(x*u+y*v) := by
  unfold spoke normSq
  grind

theorem oblique_norm (x y c s : K) :
    (normSq c s-c^2)*normSq x y =
      normSq c s*x^2+(c*x+s*y)^2-2*c*x*(c*x+s*y) := by
  unfold normSq
  grind

theorem oblique_pair (x y z w c s : K) :
    (normSq c s-c^2)*spoke x y z w =
      normSq c s*(x-z)^2+((c*x+s*y)-(c*z+s*w))^2
        -2*c*(x-z)*((c*x+s*y)-(c*z+s*w)) := by
  unfold normSq spoke
  grind

theorem relative_sign (t c x y : K)
    (same : t*x^2+y^2-2*c*x*y = t*x^2+y^2+2*c*x*y) :
    4*c*x*y=0 := by grind

end Erdos132.ProgressionRing

#print axioms Erdos132.ProgressionRing.opposite_sum
#print axioms Erdos132.ProgressionRing.directed_sum
#print axioms Erdos132.ProgressionRing.twice_projection
#print axioms Erdos132.ProgressionRing.oblique_norm
#print axioms Erdos132.ProgressionRing.oblique_pair
#print axioms Erdos132.ProgressionRing.relative_sign
