import Init

open Lean.Grind

namespace LineContactEquation

/-- The cleared circle equation for two contacts on the real coordinate line. -/
theorem productIdentity {R : Type} [CommRing R] (x u a b : R) :
    ((x-a)^2+b^2)*((u-a)^2+b^2) =
      (x-u)^2*b^2 + ((a-x)*(a-u)+b^2)^2 := by
  grind

/-- The center of a circle through distinct (x,0), (u,0) and (a,b)
satisfies both linear bisector equations. -/
theorem centerEquations {R : Type} [Field R] (x u a b c d r : R) (hxu : x ≠ u)
    (hx : (x-c)^2+d^2=r) (hu : (u-c)^2+d^2=r)
    (ha : (a-c)^2+(b-d)^2=r) :
    2*c=x+u ∧ 2*b*d=(a-x)*(a-u)+b^2 := by
  have h : (x-u)*(x+u-2*c) = 0 := by
    calc
      _ = ((x-c)^2+d^2)-((u-c)^2+d^2) := by grind
      _ = 0 := by rw [hx, hu]; grind
  have hc : 2*c=x+u := by
    rcases Field.of_mul_eq_zero h with bad | good
    · exact False.elim (hxu (AddCommGroup.sub_eq_zero_iff.mp bad))
    · grind
  refine ⟨hc, ?_⟩
  calc
    _ = (a-x)*(a+x-2*c)+b^2-(((a-c)^2+(b-d)^2)-((x-c)^2+d^2)) := by grind
    _ = _ := by rw [ha, hx, hc]; grind

/-- The product of squared distances from the third site equals four times
the squared altitude times the squared circumradius. -/
theorem circumradiusProduct {R : Type} [Field R] (x u a b c d r : R)
    (hxu : x ≠ u) (hx : (x-c)^2+d^2=r) (hu : (u-c)^2+d^2=r)
    (ha : (a-c)^2+(b-d)^2=r) :
    ((x-a)^2+b^2)*((u-a)^2+b^2)=4*b^2*r := by
  obtain ⟨hc,hd⟩ := centerEquations x u a b c d r hxu hx hu ha
  have diff : x-u = 2*(x-c) := by grind
  rw [productIdentity, ← hd, diff, ← hx]
  grind

end LineContactEquation

#print axioms LineContactEquation.productIdentity
#print axioms LineContactEquation.centerEquations
#print axioms LineContactEquation.circumradiusProduct
