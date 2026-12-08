import Init

namespace Erdos132.DiameterPolynomial
open Lean.Grind
variable {R : Type u} [Field R]

def sq (p q : R × R) : R := (q.1-p.1)^2+(q.2-p.2)^2

def gramDen (u v w : R) : R := 4*u*v-(u+v-w)^2

def gramNum (u v w l m : R) : R := v*l^2-(u+v-w)*l*m+u*m^2

def feature (p q a b : R × R) : R := sq a p-sq a q-sq b p+sq b q

private theorem cosine (p q r : R × R) : sq p q+sq p r-sq q r =
    2*((q.1-p.1)*(r.1-p.1)+(q.2-p.2)*(r.2-p.2)) := by
  unfold sq
  grind

private theorem polarization (p q a b : R × R) : feature p q a b =
    2*((a.1-b.1)*(q.1-p.1)+(a.2-b.2)*(q.2-p.2)) := by
  unfold feature sq
  grind

private theorem scalar_gram (x y s t a b : R) :
    (4*(x^2+y^2)*(s^2+t^2)-(2*(x*s+y*t))^2)*(a^2+b^2) =
    (s^2+t^2)*(2*(a*x+b*y))^2-(2*(x*s+y*t))*(2*(a*x+b*y))*(2*(a*s+b*t))+
      (x^2+y^2)*(2*(a*s+b*t))^2 := by grind

/-- The squared separation of two observers, measured from three planar anchors. -/
theorem measured_gram (p q r a b : R × R) :
    gramDen (sq p q) (sq p r) (sq q r) * sq a b =
      gramNum (sq p q) (sq p r) (sq q r) (feature p q a b) (feature p r a b) := by
  unfold gramDen gramNum
  rw [cosine,polarization,polarization]
  have rev : sq a b=(a.1-b.1)^2+(a.2-b.2)^2 := by unfold sq; grind
  rw [rev]
  exact scalar_gram _ _ _ _ _ _

/-- The denominator is four times the square of the determinant of the anchor vectors. -/
theorem measured_den (p q r : R × R) : gramDen (sq p q) (sq p r) (sq q r) =
    4*((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1))^2 := by
  unfold gramDen
  rw [cosine]
  have h (x y s t : R) : 4*(x^2+y^2)*(s^2+t^2)-(2*(x*s+y*t))^2=4*(x*t-y*s)^2 := by grind
  exact h _ _ _ _

/-- The circumradius squared is given by a cubic divided by the same quadratic. -/
theorem measured_circum (p q r o : R × R) (hq : sq o p = sq o q) (hr : sq o p = sq o r) :
    gramDen (sq p q) (sq p r) (sq q r) * sq o p = sq p q*sq p r*sq q r := by
  have same : sq p p=0 := by unfold sq; grind
  have h₁ : feature p q o p=sq p q := by unfold feature; rw [hq,same]; grind
  have h₂ : feature p r o p=sq p r := by unfold feature; rw [hr,same]; grind
  rw [measured_gram,h₁,h₂]
  unfold gramNum
  grind

#print axioms measured_gram
#print axioms measured_den
#print axioms measured_circum
end Erdos132.DiameterPolynomial
