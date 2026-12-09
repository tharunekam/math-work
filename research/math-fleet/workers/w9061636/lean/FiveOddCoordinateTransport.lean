import Mathlib

namespace BealCM.FiveFibre.OddCoordinateTransport

variable {F : Type*} [Field F]

/-- The reciprocal pointed coordinates in the monic odd-degree chart. -/
def chartX (L x : F) : F := L / x

def chartY (L x v : F) : F := L ^ 2 * v / x ^ 3

private theorem shift_denominator (L x d : F) (hx : x ≠ 0) :
    L - d * chartX L x = L * (x - d) / x := by
  unfold chartX
  field_simp
  ring

/-- The generic wild action on the reciprocal chart, including its action
on the unit L. The denominator specifies the common affine domain. -/
theorem wild_coordinates (σ : F ≃+* F) (z L x v d : F)
    (hz : z ^ 5 = 1) (hL : L ≠ 0) (hx : x ≠ 0) (hd : x - d ≠ 0)
    (hσx : σ x = z ^ 4 * (x - d)) (hσv : σ v = z ^ 2 * v) :
    σ (chartX L x) =
      z * σ L * chartX L x / (L - d * chartX L x) ∧
    σ (chartY L x v) =
      (σ L) ^ 2 * L * chartY L x v / (L - d * chartX L x) ^ 3 := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have zpower : (z ^ 4) ^ 3 = z ^ 2 := by
    calc
      (z ^ 4) ^ 3 = z ^ 2 * (z ^ 5) ^ 2 := by ring
      _ = z ^ 2 := by rw [hz]; ring
  have xaction : σ (chartX L x) = z * σ L / (x - d) := by
    simp only [chartX, map_div₀, hσx]
    apply (div_eq_div_iff
      (mul_ne_zero (pow_ne_zero 4 hz0) hd) hd).2
    calc
      σ L * (x - d) = z ^ 5 * (σ L * (x - d)) := by rw [hz]; ring
      _ = (z * σ L) * (z ^ 4 * (x - d)) := by ring
  have yaction : σ (chartY L x v) = (σ L) ^ 2 * v / (x - d) ^ 3 := by
    simp only [chartY, map_div₀, map_mul, map_pow, hσv, hσx]
    rw [mul_pow, zpower]
    field_simp
    ring
  constructor
  · rw [xaction, shift_denominator L x d hx]
    unfold chartX
    field_simp
    ring
  · rw [yaction, shift_denominator L x d hx]
    unfold chartY
    field_simp
    ring

/-- The tame action transports the reciprocal chart with its semilinear
coefficient changes explicitly retained. -/
theorem tame_coordinates (σ : F ≃+* F) (z i L x v : F)
    (hz : z ^ 5 = 1) (hL : L ≠ 0) (hx : x ≠ 0)
    (hσx : σ x = -z * x) (hσv : σ v = -i * v) :
    σ (chartX L x) = -z ^ 4 * σ L * chartX L x / L ∧
    σ (chartY L x v) = i * z ^ 2 * (σ L) ^ 2 * chartY L x v / L ^ 2 := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have xaction : σ (chartX L x) = -z ^ 4 * σ L / x := by
    simp only [chartX, map_div₀, hσx]
    apply (div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hz0) hx) hx).2
    calc
      σ L * x = z ^ 5 * (σ L * x) := by rw [hz]; ring
      _ = (-z ^ 4 * σ L) * (-z * x) := by ring
  have yaction : σ (chartY L x v) = i * z ^ 2 * (σ L) ^ 2 * v / x ^ 3 := by
    simp only [chartY, map_div₀, map_mul, map_pow, hσv, hσx]
    apply (div_eq_div_iff (pow_ne_zero 3 (mul_ne_zero (neg_ne_zero.mpr hz0) hx))
      (pow_ne_zero 3 hx)).2
    calc
      (σ L) ^ 2 * (-i * v) * x ^ 3 = -(i * (σ L) ^ 2 * v * x ^ 3) := by ring
      _ = -z ^ 5 * (i * (σ L) ^ 2 * v * x ^ 3) := by rw [hz]; ring
      _ = (i * z ^ 2 * (σ L) ^ 2 * v) * (-z * x) ^ 3 := by ring
  constructor
  · rw [xaction]
    unfold chartX
    field_simp
    ring
  · rw [yaction]
    unfold chartY
    field_simp
    ring

/-- Reduction of the wild formula at L = σL = -1, z = d = 1. -/
theorem reduced_wild (X Y : F) :
    (1 : F) * (-1) * X / (-1 - 1 * X) = X / (1 + X) ∧
    (-1 : F) ^ 2 * (-1) * Y / (-1 - 1 * X) ^ 3 = Y / (1 + X) ^ 3 := by
  by_cases h : 1 + X = 0
  · have he : X = -1 := by linear_combination h
    subst X
    simp
  · have hn : (-1 : F) - 1 * X ≠ 0 := by
      intro he
      apply h
      linear_combination -he
    constructor <;> field_simp <;> ring

/-- Reduction of the tame formula at L = σL = -1 and z = 1. -/
theorem reduced_tame (i X Y : F) :
    -(1 : F) ^ 4 * (-1) * X / (-1) = -X ∧
    i * (1 : F) ^ 2 * (-1) ^ 2 * Y / (-1) ^ 2 = i * Y := by
  constructor <;> ring

#print axioms wild_coordinates
#print axioms tame_coordinates
#print axioms reduced_wild
#print axioms reduced_tame
end BealCM.FiveFibre.OddCoordinateTransport
