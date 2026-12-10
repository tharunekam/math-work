import Mathlib

namespace Fleet661

/-- An equal-norm Gaussian axis transports the entire local progression. -/
theorem nonconjugate_axis_norm (a b Q x v : ℤ) (h : a^2+b^2=Q) :
    (a*x-b*v)^2+(b*x+a*v)^2=Q*(x^2+v^2) := by
  calc
    (a*x-b*v)^2+(b*x+a*v)^2=(a^2+b^2)*(x^2+v^2) := by ring
    _ = Q*(x^2+v^2) := by rw [h]

/-- Agreeing split orientations give a zero product of component differences. -/
theorem nonconjugate_split_agree {K : Type*} [Field K] (a b c d : K)
    (ha : a=0) (hc : c=0) : (a-c)*(b-d)=0 := by
  rw [ha,hc,sub_self,zero_mul]

/-- Opposite split orientations give a nonzero product of component differences. -/
theorem nonconjugate_split_disagree {K : Type*} [Field K] (a b c d : K)
    (ha : a=0) (hb : b≠0) (hc : c≠0) (hd : d=0) : (a-c)*(b-d)≠0 := by
  rw [ha,hd,zero_sub,sub_zero]
  exact mul_ne_zero (neg_ne_zero.mpr hc) hb

/-- Two rational-modulus-divisible reflected endpoints force the perpendicular residue. -/
theorem nonconjugate_reflection_residue {K : Type*} [Field K] (t x y z c : K)
    (ht : t≠0) (h2 : (2:K)≠0) (hy : x=t*y) (hz : x=t*z)
    (hs : y+z=2*c) : y=c := by
  have h : t*(y-z)=0 := by rw [mul_sub,← hy,← hz,sub_self]
  have he : y=z := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht)
  have h' : 2*(y-c)=0 := by linear_combination hs+he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h2)

/-- The actual perpendicular-square difference has the full squared modulus factor. -/
theorem nonconjugate_reflection_square_factor (Q v w D E : ℤ)
    (hv : Q ∣ v) (hw : Q ∣ w) (h : D*E=w^2-v^2) : Q^2 ∣ D*E := by
  obtain ⟨v',hv'⟩ := hv
  obtain ⟨w',hw'⟩ := hw
  refine ⟨w'^2-v'^2, ?_⟩
  rw [h,hv',hw']
  ring

end Fleet661
