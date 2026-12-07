import Mathlib

namespace Erdos132.QuadraticObservers

/-- Squared norm in the oblique frame of three old measured sites. -/
def normSq {R : Type*} [CommRing R] (a u b x y : R) : R :=
  a*x^2 + 2*u*x*y + b*y^2

def inner {R : Type*} [CommRing R] (a u b x y d e : R) : R :=
  a*x*d + u*(x*e+y*d) + b*y*e

def area {R : Type*} [CommRing R] (d e x y : R) : R := d*y-e*x

section identities
variable {R : Type*} [CommRing R] (a u b x y d e : R)

theorem close_two_pins :
    2*inner a u b x y d e =
      normSq a u b x y - normSq a u b (x-d) (y-e) + normSq a u b d e := by
  unfold inner normSq
  ring

theorem first_coordinate :
    normSq a u b d e * x =
      inner a u b x y d e * d + area d e x y * (-u*d-b*e) := by
  unfold normSq inner area
  ring

theorem second_coordinate :
    normSq a u b d e * y =
      inner a u b x y d e * e + area d e x y * (a*d+u*e) := by
  unfold normSq inner area
  ring

theorem square_area :
    (a*b-u^2)*(area d e x y)^2 =
      normSq a u b d e * normSq a u b x y - (inner a u b x y d e)^2 := by
  unfold normSq inner area
  ring

/-- One observer and its two old radii determine a single quadratic descriptor
in the base field. This cleared form also specializes to finite fields. -/
theorem descriptor (r s : R) (first : normSq a u b x y=r)
    (second : normSq a u b (x-d) (y-e)=s) :
    ∃ t w : R, 2*t=r-s+normSq a u b d e ∧
      normSq a u b d e*x=t*d+w*(-u*d-b*e) ∧
      normSq a u b d e*y=t*e+w*(a*d+u*e) ∧
      (a*b-u^2)*w^2=normSq a u b d e*r-t^2 := by
  refine ⟨inner a u b x y d e,area d e x y,?_,
    first_coordinate a u b x y d e,second_coordinate a u b x y d e,?_⟩
  · simpa only [first,second] using close_two_pins a u b x y d e
  · simpa only [first] using square_area a u b x y d e

end identities

/-- Writing T=X+cY expresses a line and its quadratic descriptor with a
single root coordinate, as in the exact comparison table. -/
theorem change_linear_parameter {K : Type*} [Field K]
    (x₀ y₀ vx vy c w q : K) (hw : w^2=q) (nonzero : vx+c*vy≠0) :
    let t := (x₀+w*vx)+c*(y₀+w*vy)
    let t₀ := x₀+c*y₀
    (t-t₀)^2=(vx+c*vy)^2*q ∧
      y₀+w*vy = y₀ + (vy/(vx+c*vy))*(t-t₀) := by
  let t₀ := x₀+c*y₀
  have step : (x₀+w*vx)+c*(y₀+w*vy)-(x₀+c*y₀)=w*(vx+c*vy) := by ring
  dsimp only
  rw [step]
  constructor
  · rw [mul_pow,hw,mul_comm]
  · field_simp [nonzero] <;> ring

#print axioms descriptor
#print axioms change_linear_parameter
end Erdos132.QuadraticObservers
