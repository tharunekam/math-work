import Mathlib.Tactic

namespace BealFiveThree.FreyEllipticQuotients

variable {K : Type*} [Field K] [CharP K 2]

def AS (a : K) : K := a^2 + a

def source (t z : K) : Prop := (AS t + 1) * (AS z + t) = 1

def quotient (c q s : K) : Prop := (q + 1) * (AS s + c^2*q) = 1

def elliptic (c x y : K) : Prop := y^2 + x*y = x^3 + c^2*x^2 + c^2*x

theorem double_zero (a : K) : a+a=0 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination a*h

theorem as_sum (a b : K) : AS (a+b)=AS a+AS b := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold AS
  linear_combination (a*b)*h

theorem as_translate (t : K) : AS (t+1)=AS t := by
  rw [as_sum]
  have h : AS (1 : K) = 0 := by
    simpa [AS] using (double_zero (1 : K))
  rw [h, add_zero]

theorem as_primitive_multiple {c : K} (hc : AS c=1) (t : K) :
    AS (c*t) = c^2*AS t + t := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold AS at *
  linear_combination -t*hc + t*(c-1)*h

/-- Clearing the original chart w=(z+1)/z and u=t/(t+1) gives precisely
the source double cover. Before dehomogenizing this identity also holds on the boundary. -/
theorem original_chart_identity (t z : K) :
    (t+1)^3*((z+1)^2+z^2) + (t^3+(t+1)^3)*(z+1)*z =
      (AS t+1)*(AS z+t)+1 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have sq : (z+1)^2+z^2=1 := by linear_combination (z^2+z)*h
  have cube : (t+1)^3=t*(AS t+1)+1 := by
    unfold AS
    linear_combination (t^2+t)*h
  have sum_cube : t^3+(t+1)^3=AS t+1 := by
    unfold AS
    linear_combination (t^3+t^2+t)*h
  rw [sq, sum_cube, cube]
  unfold AS
  ring

theorem quotient_iff {c : K} (hc : AS c=1) (t z : K) :
    quotient c (AS t) (z+c*t) ↔ source t z := by
  have idem := double_zero (c^2*AS t)
  have eq : AS (z+c*t)+c^2*AS t=AS z+t := by
    rw [as_sum, as_primitive_multiple hc]
    linear_combination idem
  unfold quotient source
  rw [eq]

/-- Quotient involution in both affine coordinates. -/
theorem involution {c : K} (hc : AS c=1) (t z : K) :
    (source (t+1) (z+c) ↔ source t z) ∧
      (z+c)+c*(t+1)=z+c*t := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have j : AS (z+c)+(t+1)=AS z+t := by
    rw [as_sum, hc]
    linear_combination h
  constructor
  · unfold source
    rw [as_translate, j]
  · linear_combination c*h

/-- The second quotient comes from the conjugate primitive cube root. Together
the two affine quotient maps recover the source coordinates. -/
theorem two_quotient_coordinates {c : K} (hc : AS c=1) (t z : K) :
    AS (c+1)=1 ∧ (z+c*t)+(z+(c+1)*t)=t ∧ (z+c*t)+c*t=z := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  refine ⟨(as_translate c).trans hc, ?_, ?_⟩
  · linear_combination (z+c*t)*h
  · linear_combination (c*t)*h

/-- The maps to the two ordinary elliptic cubics in Weierstrass coordinates. -/
theorem quotient_cubic {c q s : K} (hs : quotient c q s) :
    elliptic c (c^2*(q+1)) (s*(c^2*(q+1))) := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold quotient AS at hs
  unfold elliptic
  linear_combination (c^4*(q+1))*hs - (c^6*(q+1)^3)*h

theorem quotient_cubic_map {c : K} (hc : AS c=1) {t z : K} (hz : source t z) :
    elliptic c (c^2*(AS t+1)) ((z+c*t)*(c^2*(AS t+1))) :=
  quotient_cubic ((quotient_iff hc t z).2 hz)

#print axioms original_chart_identity
#print axioms quotient_iff
#print axioms involution
#print axioms two_quotient_coordinates
#print axioms quotient_cubic_map
end BealFiveThree.FreyEllipticQuotients
