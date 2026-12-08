module
prelude
public import Init.Grind
public import Init.Tactics
@[expose] public section

namespace Erdos132.CollinearArms

variable {K : Type} [Lean.Grind.CommRing K]

def normSq (x y : K) := x^2+y^2

def spoke (x y u v : K) := (x-u)^2+(y-v)^2

theorem third_collinear_spoke (x y u v a : K) :
    spoke x y (a*u) (a*v) =
      a*spoke x y u v + (1-a)*normSq x y + (a^2-a)*normSq u v := by
  unfold spoke normSq
  grind

theorem recover_arm_parameter (u v a : K) :
    normSq u v + normSq (a*u) (a*v) - spoke u v (a*u) (a*v) =
      2*a*normSq u v := by
  unfold normSq spoke
  grind

theorem scaled_cross_length (u v x y a b : K) :
    spoke (a*u) (a*v) (b*x) (b*y) =
      a^2*normSq u v + b^2*normSq x y - 2*a*b*(u*x+v*y) := by
  unfold spoke normSq
  grind

theorem triangle_discriminant (u v a : K) :
    let m := normSq u v
    let n := normSq (a*u) (a*v)
    let d := spoke u v (a*u) (a*v)
    (m+n-d)^2=4*m*n := by
  dsimp only
  rw [recover_arm_parameter]
  unfold normSq
  grind

end Erdos132.CollinearArms

#print axioms Erdos132.CollinearArms.third_collinear_spoke
#print axioms Erdos132.CollinearArms.recover_arm_parameter
#print axioms Erdos132.CollinearArms.scaled_cross_length
#print axioms Erdos132.CollinearArms.triangle_discriminant
