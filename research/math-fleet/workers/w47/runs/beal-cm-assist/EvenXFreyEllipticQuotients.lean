import FreyEllipticQuotients

namespace BealFiveThree.FreyEllipticQuotients

variable {K : Type*} [Field K] [CharP K 2]

def evenXSource (x y : K) : Prop := AS y=x^5
def evenXElliptic (d q s : K) : Prop := AS s=q^3+d*q

/-- Reciprocal coordinates x=1/u and y=w/u³ identify the even-X Frey
curve with y²+y=x⁵ on their common open chart. -/
theorem evenX_reciprocal (u w : K) (hu : u ≠ 0) :
    evenXSource u⁻¹ (w/u^3) ↔ w^2+u^3*w=u := by
  have scaled : (AS (w/u^3) - u⁻¹^5)*u^6 = w^2+u^3*w-u := by
    unfold AS
    field_simp [hu] <;> ring
  unfold evenXSource
  constructor
  · intro h
    rw [h, sub_self, zero_mul] at scaled
    exact sub_eq_zero.mp scaled.symm
  · intro h
    rw [h, sub_self] at scaled
    exact sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_right (pow_ne_zero 6 hu))

theorem as_multiple (b x : K) : AS (b*x)=b^2*AS x+AS b*x := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold AS
  linear_combination -(b^2*x)*h

theorem fifth_power_over_AS (x : K) : x^5=(AS (AS x)+1)*x+AS x := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold AS
  linear_combination -(x^4+x^3+x^2+x)*h

theorem evenX_coordinate_identity {d : K} (hd : AS d=1) (x y : K) :
    AS (y+(AS x+d)*x)+((AS x)^3+d*AS x) = AS y+x^5 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  let q := AS x
  change AS (y+(q+d)*x)+(q^3+d*q) = AS y+x^5
  have constant : (q+d)^2*q + (q^3+d*q) = q := by
    unfold AS at hd
    linear_combination q*hd + (q^2*(q+d))*h
  have fifth : x^5=(AS q+1)*x+q := fifth_power_over_AS x
  rw [as_sum, as_multiple, as_sum q d, hd]
  change AS y + ((q+d)^2*q+(AS q+1)*x)+(q^3+d*q) = AS y+x^5
  linear_combination constant - fifth

theorem sum_zero_iff_equal (a b : K) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    linear_combination h - double_zero b
  · rintro rfl
    exact double_zero _

theorem evenX_quotient_iff {d : K} (hd : AS d=1) (x y : K) :
    evenXElliptic d (AS x) (y+(AS x+d)*x) ↔ evenXSource x y := by
  unfold evenXElliptic evenXSource
  rw [← sum_zero_iff_equal, ← sum_zero_iff_equal (AS y) (x^5),
      evenX_coordinate_identity hd]

theorem evenX_deck_coordinates (d x y : K) :
    AS (x+1)=AS x ∧
      (y+(AS x+d))+(AS (x+1)+d)*(x+1)=y+(AS x+d)*x := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  refine ⟨as_translate x, ?_⟩
  rw [as_translate]
  linear_combination (AS x+d)*h

theorem evenX_reconstruction (d x y : K) :
    (y+(AS x+d)*x)+(y+(AS x+(d+1))*x)=x := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination (y+(AS x+d)*x)*h

#print axioms evenX_reciprocal
#print axioms evenX_coordinate_identity
#print axioms evenX_quotient_iff
#print axioms evenX_deck_coordinates
#print axioms evenX_reconstruction
end BealFiveThree.FreyEllipticQuotients
