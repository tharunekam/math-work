import Mathlib

namespace Fleet661

-- Algebraic interfaces for the Gaussian rotation congruence, not a root proof.
theorem rotated_norm_collision_factor {R : Type*} [CommRing R]
    (a abar b bbar c cbar w wbar : R) :
    (wbar*a-w*b)*(w*abar-wbar*bbar) -
      (wbar*a-w*c)*(w*abar-wbar*cbar) =
      w*wbar*(b*bbar-c*cbar) -
      wbar^2*a*(bbar-cbar) - w^2*abar*(b-c) := by
  ring

theorem rotated_norm_collision_divides {R : Type*} [CommRing R]
    (a abar b bbar c cbar w wbar : R)
    (h : (wbar*a-w*b)*(w*abar-wbar*bbar) =
      (wbar*a-w*c)*(w*abar-wbar*cbar)) :
    w ∣ wbar^2*a*(bbar-cbar) := by
  refine ⟨wbar*(b*bbar-c*cbar)-w*abar*(b-c), ?_⟩
  linear_combination -h

theorem rotated_collision_bezout_cancel {R : Type*} [CommRing R]
    (w f delta g j : R) (hb : g*f+j*w=1)
    (hd : w ∣ f*delta) : w ∣ delta := by
  rcases hd with ⟨q, hq⟩
  refine ⟨g*q+j*delta, ?_⟩
  calc
    delta = (g*f+j*w)*delta := by rw [hb, one_mul]
    _ = w*(g*q+j*delta) := by linear_combination g*hq

theorem rotated_split_component_residual {R : Type*} [CommRing R]
    (ax ay bx byCoord u v r : R) :
    ((v*ax+u*ay)-(v*bx-u*byCoord) +
      r*((v*ay-u*ax)-(v*byCoord+u*bx))) -
      (v*((ax-bx)+r*(ay-byCoord)) -
      r*u*((ax+bx)+r*(ay+byCoord))) =
      u*(ay+byCoord)*(r^2+1) := by
  ring

end Fleet661
