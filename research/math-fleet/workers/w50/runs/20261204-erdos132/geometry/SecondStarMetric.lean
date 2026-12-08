import Mathlib

namespace Erdos132.SecondStarMetric

/-- Equal lengths of u, v and au+bv determine the normalized mixed Gram entry. -/
theorem recover {K : Type*} [Field K] (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (2:K) ≠ 0) (third : a^2+2*c*a*b+b^2=1) :
    c=(1-a^2-b^2)/(2*a*b) := by
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hs ha) hb)).mpr
  linear_combination third

theorem in_subfield (K : Subfield ℝ) {a b c : ℝ} (ha : a∈K) (hb : b∈K)
    (an : a≠0) (bn : b≠0) (third : a^2+2*c*a*b+b^2=1) : c∈K := by
  rw [recover a b c an bn (by norm_num) third]
  exact K.div_mem (K.sub_mem (K.sub_mem K.one_mem (K.pow_mem ha 2)) (K.pow_mem hb 2))
    (K.mul_mem (K.mul_mem (K.natCast_mem 2) ha) hb)

theorem every_square_in_field (K : Subfield ℝ) {a b c x y : ℝ}
    (ha : a∈K) (hb : b∈K) (an : a≠0) (bn : b≠0)
    (third : a^2+2*c*a*b+b^2=1) (hx : x∈K) (hy : y∈K) :
    x^2+2*c*x*y+y^2 ∈ K := by
  have hc := in_subfield K ha hb an bn third
  have htwo : (2:ℝ)∈K := K.natCast_mem 2
  exact K.add_mem (K.add_mem (K.pow_mem hx 2) (K.mul_mem (K.mul_mem (K.mul_mem htwo hc) hx) hy))
    (K.pow_mem hy 2)

/-- Noncollinear equal spokes give |c|<1 through the determinant of their
two-dimensional Gram matrix, in physical Cartesian coordinates. -/
theorem normalized_det (x y u v d c : ℝ)
    (first : x^2+y^2=d) (second : u^2+v^2=d) (mixed : x*u+y*v=d*c) :
    (x*v-y*u)^2=d^2*(1-c^2) := by
  have id : (x*v-y*u)^2=(x^2+y^2)*(u^2+v^2)-(x*u+y*v)^2 := by ring
  rw [id,first,second,mixed]
  ring

theorem positive_shape {x y u v d c : ℝ}
    (first : x^2+y^2=d) (second : u^2+v^2=d) (mixed : x*u+y*v=d*c)
    (independent : x*v-y*u ≠ 0) : -1<c ∧ c<1 := by
  have e := normalized_det x y u v d c first second mixed
  have detpos : 0<(x*v-y*u)^2 := sq_pos_of_ne_zero independent
  have pos : 0<d^2*(1-c^2) := e ▸ detpos
  have less : 0<1-c^2 := pos_of_mul_pos_right pos (sq_nonneg d)
  constructor <;> nlinarith only [less,sq_nonneg (c+1),sq_nonneg (c-1)]

#print axioms recover
#print axioms in_subfield
#print axioms every_square_in_field
#print axioms normalized_det
#print axioms positive_shape
end Erdos132.SecondStarMetric
