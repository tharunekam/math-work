import FourProgressionCoordinates

namespace Erdos132.FiveDistanceRuler

open Erdos132.FourProgression (spoke)

theorem three_term (x y d : ℝ) :
    spoke x y (-d)-2*spoke x y 0+spoke x y d=2*d^2 := by
  unfold spoke
  ring

theorem recover_scaled_x (x y d : ℝ) :
    spoke x y (-d)-spoke x y 0-d^2=2*d*x := by
  unfold spoke
  ring

theorem fourth_equation (x y d t : ℝ) :
    d*(spoke x y t-spoke x y 0-t^2)+
      t*(spoke x y (-d)-spoke x y 0-d^2)=0 := by
  unfold spoke
  ring

theorem scaled_height (x y d : ℝ) :
    4*d^2*spoke x y 0-(spoke x y (-d)-spoke x y 0-d^2)^2=4*d^2*y^2 := by
  unfold spoke
  ring

theorem complete_spokes {x y d t A B C D : ℝ} (positive : 0<d)
    (left : spoke x y (-d)=A) (center : spoke x y 0=B)
    (three : A-2*B+C=2*d^2) (four : d*(D-B-t^2)+t*(A-B-d^2)=0) :
    spoke x y d=C ∧ spoke x y t=D := by
  have third := three_term x y d
  have fourth := fourth_equation x y d t
  rw [left,center] at third fourth
  have eq : d*(spoke x y t-D)=0 := by linear_combination fourth - four
  exact ⟨by linarith only [three,third],sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left positive.ne')⟩

theorem seven_from_seventeen {n off unsigned : ℕ} (order : 17≤n) (pins : n=4+off)
    (signs : off≤2*unsigned) : 7≤unsigned := by omega

end Erdos132.FiveDistanceRuler

#print axioms Erdos132.FiveDistanceRuler.three_term
#print axioms Erdos132.FiveDistanceRuler.recover_scaled_x
#print axioms Erdos132.FiveDistanceRuler.fourth_equation
#print axioms Erdos132.FiveDistanceRuler.scaled_height
#print axioms Erdos132.FiveDistanceRuler.complete_spokes
#print axioms Erdos132.FiveDistanceRuler.seven_from_seventeen
