import Mathlib.Tactic.Ring

namespace Erdos132.AntipodalFrame

variable {K : Type*} [CommRing K]

def normSq (x y : K) : K := x^2+y^2

def spoke (x y u v : K) : K := (x-u)^2+(y-v)^2

theorem opposite_sum (x y u v : K) :
    spoke x y u v+spoke x y (-u) (-v)=2*(normSq x y+normSq u v) := by
  unfold spoke normSq
  ring

theorem opposite_difference (x y u v : K) :
    spoke x y (-u) (-v)-spoke x y u v=4*(x*u+y*v) := by
  unfold spoke
  ring

theorem oblique_norm (x y c s : K) :
    (normSq c s-c^2)*normSq x y =
      normSq c s*x^2+(c*x+s*y)^2-2*c*x*(c*x+s*y) := by
  unfold normSq
  ring

theorem oblique_pair (x y z w c s : K) :
    (normSq c s-c^2)*spoke x y z w =
      normSq c s*(x-z)^2+((c*x+s*y)-(c*z+s*w))^2
        -2*c*(x-z)*((c*x+s*y)-(c*z+s*w)) := by
  unfold normSq spoke
  ring

theorem two_radii_identity (x y c s : K) :
    spoke x y c s+spoke x y (-c) (-s)-spoke x y 1 0-spoke x y (-1) 0=
      2*(normSq c s-1) := by
  unfold spoke normSq
  ring

theorem off_bisectors {outside onBisectors elsewhere : Nat}
    (places : 12 ≤ outside) (split : outside=onBisectors+elsewhere)
    (bisectors : onBisectors ≤ 4) : 8 ≤ elsewhere := by omega

theorem three_radii {a b : Nat} (ha : a≤4) (hb : b≤4) : a+b<12 := by omega

end Erdos132.AntipodalFrame

#print axioms Erdos132.AntipodalFrame.opposite_sum
#print axioms Erdos132.AntipodalFrame.opposite_difference
#print axioms Erdos132.AntipodalFrame.oblique_norm
#print axioms Erdos132.AntipodalFrame.oblique_pair
#print axioms Erdos132.AntipodalFrame.two_radii_identity
#print axioms Erdos132.AntipodalFrame.off_bisectors
#print axioms Erdos132.AntipodalFrame.three_radii
