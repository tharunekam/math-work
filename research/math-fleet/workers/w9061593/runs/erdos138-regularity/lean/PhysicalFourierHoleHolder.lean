import Mathlib

open scoped BigOperators
open Finset
namespace E138Regularity.PhysicalProbeSampling

/-- Four-factor Hölder written with integer powers, obtained from three
finite Cauchy–Schwarz applications. -/
theorem physical_four_factor_holder {I : Type*} (T : Finset I) (a b c d : I → ℝ) :
    (∑ i∈T,(a i*b i)*(c i*d i))^4 ≤
      ((∑ i∈T,(a i)^4)*(∑ i∈T,(b i)^4))*((∑ i∈T,(c i)^4)*(∑ i∈T,(d i)^4)) := by
  have pair (f g : I → ℝ) : (∑ i∈T,(f i*g i)^2)^2 ≤ (∑ i∈T,(f i)^4)*(∑ i∈T,(g i)^4) := by
    simpa only [mul_pow,← pow_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq T (fun i => (f i)^2) (fun i => (g i)^2))
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => a i*b i) (fun i => c i*d i)
  calc
    _ = ((∑ i∈T,(a i*b i)*(c i*d i))^2)^2 := by rw [← pow_mul]
    _ ≤ ((∑ i∈T,(a i*b i)^2)*(∑ i∈T,(c i*d i)^2))^2 := pow_le_pow_left₀ (sq_nonneg _) cs 2
    _ = (∑ i∈T,(a i*b i)^2)^2 * (∑ i∈T,(c i*d i)^2)^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul (pair a b) (pair c d) (sq_nonneg _) (mul_nonneg
      (Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.sum_nonneg (fun _ _ => by positivity)))

/-- A single hole-spectrum factor and three unrestricted retained factors
cost at most one eighth of the true template energy. The comparison uses
only fourth moments and has no dependence on the number of frequencies. -/
theorem one_true_hole_fourier_cost {I : Type*} (T : Finset I) (hole a b c : I → ℝ) (J : ℝ)
    (nonneg : 0≤J) (small : (∑ i∈T,(hole i)^4)≤J/4096)
    (ha : (∑ i∈T,(a i)^4)≤J) (hb : (∑ i∈T,(b i)^4)≤J) (hc : (∑ i∈T,(c i)^4)≤J) :
    (∑ i∈T,(hole i*a i)*(b i*c i))≤J/8 := by
  let S := ∑ i∈T,(hole i*a i)*(b i*c i)
  have cap (f : I → ℝ) : 0≤∑ i∈T,(f i)^4 := Finset.sum_nonneg (fun _ _ => by positivity)
  have first := mul_le_mul small ha (cap a) (by positivity : 0≤J/4096)
  have last := mul_le_mul hb hc (cap c) nonneg
  have fourth : S^4≤(J/8)^4 := calc
    _ ≤ _ := physical_four_factor_holder T hole a b c
    _ ≤ ((J/4096)*J)*(J*J) := mul_le_mul first last
      (mul_nonneg (cap b) (cap c)) (mul_nonneg (by positivity) nonneg)
    _ = _ := by ring
  change S≤J/8
  by_contra! bad
  have j0 : 0≤J/8 := by positivity
  have gain := mul_pos (sub_pos.mpr bad) (by linarith only [bad,j0] : 0<S+J/8)
  have sq : (J/8)^2<S^2 := by nlinarith only [gain]
  have gain2 := mul_pos (sub_pos.mpr sq) (by linarith only [sq,sq_nonneg (J/8)] : 0<S^2+(J/8)^2)
  nlinarith only [gain2,fourth]

end E138Regularity.PhysicalProbeSampling
