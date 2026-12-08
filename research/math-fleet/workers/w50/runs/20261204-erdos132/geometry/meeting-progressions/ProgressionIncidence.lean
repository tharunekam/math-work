import ProgressionRing

namespace Erdos132.ProgressionRing

variable {K : Type} [Lean.Grind.CommRing K]

def detTwo (a b c d : K) : K := a*d-b*c

def detThree (a b c d e f g h i : K) : K :=
  a*detTwo e f h i-b*detTwo d f g i+c*detTwo d e g h

theorem linear_image_area (a b c d x y u v : K) :
    detTwo (a*x+b*y) (c*x+d*y) (a*u+b*v) (c*u+d*v) =
      detTwo a b c d * detTwo x y u v := by
  unfold detTwo
  grind

theorem circle_lift {x y cx cy r : K} (h : spoke x y cx cy = r) :
    normSq x y = 2*cx*x+2*cy*y + (r-normSq cx cy) := by
  unfold spoke at h
  unfold normSq
  grind

theorem lifted_plane (a b c d e f g h i j k : K)
    (p : c = j*a+k*b) (q : f = j*d+k*e) (s : i = j*g+k*h) :
    detThree a b c d e f g h i = 0 := by
  rw [p, q, s]
  unfold detThree detTwo
  grind

theorem four_pin_circle (b s x y : K) :
    let q := 1+b
    normSq (2*q*x-3*q) (2*q*y-3*s) - normSq (2*q-3*q) (-3*s) =
      2*q*(2*q*(normSq x y+2)-6*(q*x+s*y)) := by
  dsimp [normSq]
  grind

theorem equal_arm_spoke {b s : K} (unit : normSq b s = 1) :
    (1+b)*b+s*s=1+b := by
  unfold normSq at unit
  grind

end Erdos132.ProgressionRing

#print axioms Erdos132.ProgressionRing.linear_image_area
#print axioms Erdos132.ProgressionRing.circle_lift
#print axioms Erdos132.ProgressionRing.lifted_plane
#print axioms Erdos132.ProgressionRing.four_pin_circle
#print axioms Erdos132.ProgressionRing.equal_arm_spoke
