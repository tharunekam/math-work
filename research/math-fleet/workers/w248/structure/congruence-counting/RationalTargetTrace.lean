import Lean
open Lean Grind
set_option maxHeartbeats 1000000

universe u

namespace MO515077.RationalTargets

theorem integral_target_det
    (q x y z w a b c d : Int) (hw : x*w-y*z=1) (ha : a*d-b*c=q*q) :
    (q*x-a)*(q*w-d)-(q*y-b)*(q*z-c) =
      -q*(x*d-y*c-z*b+w*a-2*q) := by
  calc
    _ = q^2*(x*w-y*z)-q*(x*d-y*c-z*b+w*a)+(a*d-b*c) := by grind
    _ = _ := by rw [hw, ha] <;> grind

theorem two_target_det
    (q r a b c d x y z w : Int)
    (ha : a*d-b*c=q*q) (hb : x*w-y*z=r*r) :
    (r*a-q*x)*(r*d-q*w)-(r*b-q*y)*(r*c-q*z) =
      -(q*r)*(a*w-b*z-c*y+d*x-2*q*r) := by
  calc
    _ = r^2*(a*d-b*c)+q^2*(x*w-y*z)-q*r*(a*w-b*z-c*y+d*x) := by grind
    _ = _ := by rw [ha, hb] <;> grind

theorem cancel_denominator_square (n q k Δ u v : Int)
    (hunit : u*q+v*n^2=1) (h : n^2*k=q*Δ) : n^2 ∣ Δ := by
  refine ⟨u*k+v*Δ, ?_⟩
  calc
    Δ = (u*q+v*n^2)*Δ := by rw [hunit] <;> grind
    _ = u*(q*Δ)+v*n^2*Δ := by grind
    _ = _ := by rw [← h] <;> grind

theorem rational_trace_divisible
    (n q x y z w a b c d e f g h u v : Int)
    (hw : x*w-y*z=1) (ha : a*d-b*c=q*q) (hunit : u*q+v*n^2=1)
    (h₀ : q*x-a=n*e) (h₁ : q*y-b=n*f)
    (h₂ : q*z-c=n*g) (h₃ : q*w-d=n*h) :
    n^2 ∣ x*d-y*c-z*b+w*a-2*q := by
  apply cancel_denominator_square n q (-(e*h-f*g)) _ u v hunit
  have hd := integral_target_det q x y z w a b c d hw ha
  rw [h₀,h₃,h₁,h₂] at hd
  calc
    _ = -((n*e)*(n*h)-(n*f)*(n*g)) := by grind
    _ = _ := by rw [hd] <;> grind

theorem cayley_coordinates {R : Type u} [CommRing R] (a b c d : R)
    (hdet : a*d-b*c=1) :
    a*a+b*c+1=(a+d)*a ∧ a*b+b*d=(a+d)*b ∧
    c*a+d*c=(a+d)*c ∧ c*b+d*d+1=(a+d)*d := by
  refine ⟨?_, by grind, by grind, ?_⟩
  · calc
      _ = (a+d)*a+(1-(a*d-b*c)) := by grind
      _ = _ := by rw [hdet] <;> grind
  · calc
      _ = (a+d)*d+(1-(a*d-b*c)) := by grind
      _ = _ := by rw [hdet] <;> grind

theorem trace_zero_square {R : Type u} [CommRing R] (a b c d : R)
    (hdet : a*d-b*c=1) (ht : a+d=0) :
    a*a+b*c = -1 ∧ a*b+b*d=0 ∧ c*a+d*c=0 ∧ c*b+d*d= -1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cayley_coordinates a b c d hdet
  exact ⟨by grind, by grind, by grind, by grind⟩

#print axioms rational_trace_divisible
#print axioms two_target_det
#print axioms trace_zero_square

end MO515077.RationalTargets
