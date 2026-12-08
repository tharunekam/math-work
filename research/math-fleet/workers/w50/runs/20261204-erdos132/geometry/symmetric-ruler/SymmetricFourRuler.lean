import FourProgressionCoordinates

namespace Erdos132.SymmetricFourRuler

open Erdos132.FourProgression (spoke)

theorem interpolate (x y t : ℝ) :
    spoke x y (-1) + spoke x y 1 - spoke x y (-t) - spoke x y t = 2*(1-t^2) ∧
    spoke x y (-t) - spoke x y t = t*(spoke x y (-1)-spoke x y 1) := by
  unfold spoke
  constructor <;> ring

theorem recover_outer (x y : ℝ) :
    spoke x y (-1)-spoke x y 1 = 4*x ∧
    spoke x y (-1)+spoke x y 1-2 = 2*(x^2+y^2) := by
  unfold spoke
  constructor <;> ring

theorem recover_height (x y : ℝ) :
    8*(spoke x y (-1)+spoke x y 1-2) -
      (spoke x y (-1)-spoke x y 1)^2 = 16*y^2 := by
  unfold spoke
  ring

theorem matched_spokes {x y t A B C D : ℝ}
    (left : spoke x y (-1) = A) (right : spoke x y 1 = B)
    (sum : A+B-C-D=2*(1-t^2)) (diff : C-D=t*(A-B)) :
    spoke x y (-t)=C ∧ spoke x y t=D := by
  obtain ⟨hs,hd⟩ := interpolate x y t
  rw [left,right] at hs hd
  constructor <;> linarith

theorem different_site_same_outer {x y z w : ℝ}
    (left : spoke x y (-1) = spoke z w (-1)) (right : spoke x y 1 = spoke z w 1) :
    x=z ∧ y^2=w^2 := by
  obtain ⟨X,_⟩ := recover_outer x y
  obtain ⟨Z,_⟩ := recover_outer z w
  rw [left,right] at X
  have eq : x=z := by linarith
  subst z
  unfold spoke at left
  exact ⟨rfl,by linarith⟩

theorem rectangle_lengths (x y : ℝ) :
    (x-(-x))^2+(y-y)^2=4*x^2 ∧
    (x-x)^2+(y-(-y))^2=4*y^2 ∧
    (x-(-x))^2+(y-(-y))^2=4*(x^2+y^2) := by
  constructor
  · ring
  constructor <;> ring

theorem two_large_orbits {a b c : ℕ} (ha : a≤4) (hb : b≤4) (hc : c≤4)
    (total : 9≤a+b+c) : (3≤a ∧ 3≤b) ∨ (3≤a ∧ 3≤c) ∨ (3≤b ∧ 3≤c) := by
  omega

end Erdos132.SymmetricFourRuler

#print axioms Erdos132.SymmetricFourRuler.interpolate
#print axioms Erdos132.SymmetricFourRuler.recover_outer
#print axioms Erdos132.SymmetricFourRuler.recover_height
#print axioms Erdos132.SymmetricFourRuler.matched_spokes
#print axioms Erdos132.SymmetricFourRuler.different_site_same_outer
#print axioms Erdos132.SymmetricFourRuler.rectangle_lengths
#print axioms Erdos132.SymmetricFourRuler.two_large_orbits
