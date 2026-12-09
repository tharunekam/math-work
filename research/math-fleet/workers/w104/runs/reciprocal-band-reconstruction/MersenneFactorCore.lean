import Mathlib

/-! Arithmetic core for the Mersenne divisor parametrization.
Research-only, not an OMA solution. No kernel verdict is claimed. -/
namespace MathFleet.W104.MersenneFactor

theorem scaled_factor (v w V y M : ℤ)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (v*w*y)^2 = 9*(v*w^2)^2*V^2 - (v*w^2)*M) :
    v * ((3*w*V-y)*(3*w*V+y)) = M := by
  have he : (v*w^2) * (v*((3*w*V-y)*(3*w*V+y))-M) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp he with h0 | h0
  · exact False.elim ((mul_ne_zero hv (pow_ne_zero _ hw)) h0)
  · exact sub_eq_zero.mp h0

theorem divisibility (v w V y M : ℤ)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (v*w*y)^2 = 9*(v*w^2)^2*V^2 - (v*w^2)*M) :
    v ∣ M := by
  exact ⟨(3*w*V-y)*(3*w*V+y), (scaled_factor v w V y M hv hw h).symm⟩

theorem impossible_sum_mod_three (A B w V : ℤ)
    (ha : A % 3 = 1) (hb : B % 3 = 1)
    (hs : A+B=6*w*V) : False := by
  have hd : (3:ℤ) ∣ A+B := ⟨2*w*V, by rw [hs]; ring⟩
  omega

end MathFleet.W104.MersenneFactor
