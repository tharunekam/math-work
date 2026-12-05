import Mathlib.Tactic

/-! Evaluate the three repeated-node terms in the scalar moment at length 2q−1. -/

namespace W91.OneOmissionScalar

variable {K : Type*} [Field K]

/-- The scaled sum of the three barycentric weights. -/
def threeWeights (v x : K) : K :=
  v^3 * (x / ((v-v^2)*(v-v^3)) +
    x^2 / ((v^2-v)*(v^2-v^3)) + x^3 / ((v^3-v)*(v^3-v^2)))

theorem threeWeights_eq (v x : K) (hv : v ≠ 0)
    (hminus : v-1 ≠ 0) (hplus : v+1 ≠ 0) :
    threeWeights v x = x*(x-v)*(x-1) / ((v-1)^2*(v+1)) := by
  unfold threeWeights
  rw [show v-v^2 = -v*(v-1) by ring, show v-v^3 = -v*(v-1)*(v+1) by ring,
    show v^2-v = v*(v-1) by ring, show v^2-v^3 = -(v^2)*(v-1) by ring,
    show v^3-v = v*(v-1)*(v+1) by ring, show v^3-v^2 = v^2*(v-1) by ring]
  field_simp [hv,hminus,hplus]
  ring

/-- The omitted-factor coefficient in the original conjugate variables. -/
theorem oneOmissionCoeff_eq (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hsep : x-y ≠ 0) (htrace : x+y ≠ 0) :
    threeWeights (x/y) x / (x*y) =
      x*y*(x-1)*(y-1) / ((x-y)^2*(x+y)) := by
  have hm : x/y-1 = (x-y)/y := by field_simp [hy]
  have hp : x/y+1 = (x+y)/y := by field_simp [hy]
  have hd : x-x/y = x*(y-1)/y := by field_simp [hy]
  rw [threeWeights_eq _ _ (div_ne_zero hx hy)
    (hm.symm ▸ div_ne_zero hsep hy) (hp.symm ▸ div_ne_zero htrace hy), hm,hp,hd]
  field_simp [hx,hy,hsep,htrace]

/-- This normalized scalar is the sum over the nonzero phases. -/
theorem oneOmissionMoment_eq (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hsep : x-y ≠ 0) (htrace : x+y ≠ 0) :
    -1 - threeWeights (x/y) x / (x*y) =
      -((x+y)^3-5*(x*y)*(x+y)+(x*y)^2+x*y) / ((x-y)^2*(x+y)) := by
  rw [oneOmissionCoeff_eq x y hx hy hsep htrace]
  field_simp [hsep,htrace]
  ring

theorem oneOmissionMoment_ne_zero_iff (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hsep : x-y ≠ 0) (htrace : x+y ≠ 0) :
    -1 - threeWeights (x/y) x / (x*y) ≠ 0 ↔
      (x+y)^3-5*(x*y)*(x+y)+(x*y)^2+x*y ≠ 0 := by
  rw [oneOmissionMoment_eq x y hx hy hsep htrace]
  constructor
  · intro hG hzero
    apply hG
    rw [hzero,neg_zero,zero_div]
  · intro hG
    exact div_ne_zero (neg_ne_zero.mpr hG) (mul_ne_zero (pow_ne_zero 2 hsep) htrace)

end W91.OneOmissionScalar
