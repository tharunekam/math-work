import FourProgressionCoordinates

namespace Erdos132.SixDistanceRuler

open Erdos132.FourProgression (spoke)

theorem rational_observer (x y p q : ℝ) :
    2*(q-p)*x=q^2-p^2+spoke x y p-spoke x y q := by
  unfold spoke
  ring

theorem interpolate_remaining (x y p r D X : ℝ) (coordinate : X=D*x) :
    D*spoke x y r = D*spoke x y p+(r-p)*(D*(r+p)-2*X) := by
  rw [coordinate]
  unfold spoke
  ring

theorem height_numerator (x y p D X : ℝ) (coordinate : X=D*x) :
    D^2*spoke x y p-(X-D*p)^2=D^2*y^2 := by
  rw [coordinate]
  unfold spoke
  ring

theorem two_anchor_injective {x y z w : ℝ}
    (left : spoke x y 0=spoke z w 0) (right : spoke x y 1=spoke z w 1) :
    x=z ∧ y^2=w^2 := by
  have h := rational_observer x y 0 1
  have k := rational_observer z w 0 1
  rw [left,right] at h
  have ex : x=z := by linarith
  subst z
  unfold spoke at left
  exact ⟨rfl,by linarith⟩

theorem full_or_six_low {low full : ℕ} (unsigned : 7≤low+full) :
    2≤full ∨ 6≤low := by omega

theorem seven_unsigned {n unsigned : ℕ} (size : 17≤n)
    (reflections : n≤4+2*unsigned) : 7≤unsigned := by omega

end Erdos132.SixDistanceRuler

#print axioms Erdos132.SixDistanceRuler.rational_observer
#print axioms Erdos132.SixDistanceRuler.interpolate_remaining
#print axioms Erdos132.SixDistanceRuler.height_numerator
#print axioms Erdos132.SixDistanceRuler.two_anchor_injective
#print axioms Erdos132.SixDistanceRuler.full_or_six_low
#print axioms Erdos132.SixDistanceRuler.seven_unsigned
