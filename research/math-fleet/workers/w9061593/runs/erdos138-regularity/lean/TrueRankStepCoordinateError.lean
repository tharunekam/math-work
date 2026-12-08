import ActualAmbientSquareCubeStateStep

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- On the next dimension's exact smaller horizon the leading
coefficient error costs at most one unit of 1/D in an ambient coordinate.
All exponents are independent of the number of prior rows. -/
theorem true_rank_step_coordinate_error (D M n b t : ℕ) (v h : ℝ)
    (dp : 0<D) (nmax : n≤M) (bmax : b≤D^12) (tmax : t≤2) (vmax : |v|≤D)
    (err : ((M*D^64:ℕ):ℝ)^(t+1)*|h|≤(D:ℝ)^33) :
    (n:ℝ)^(t+1)*|((b:ℝ)^t*h)*v|≤(D:ℝ)⁻¹ := by
  let x : ℝ := D
  let z := (n:ℝ)^(t+1)*|h|
  have xp : 0<x := by exact_mod_cast dp
  have x1 : 1≤x := by exact_mod_cast dp
  have br : (b:ℝ)≤x^12 := by exact_mod_cast bmax
  have nr : (n:ℝ)≤M := by exact_mod_cast nmax
  have tBound : (b:ℝ)^t≤x^24 := calc
    _ ≤ (x^12)^t := pow_le_pow_left₀ (Nat.cast_nonneg b) br t
    _ = x^(12*t) := (pow_mul x 12 t).symm
    _ ≤ _ := pow_le_pow_right₀ x1 (by omega)
  have h1 : 1≤x^64 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one x1 64
  have ampl : x^59≤(x^64)^(t+1) := calc
    _ ≤ x^64 := pow_le_pow_right₀ x1 (by decide)
    _ = (x^64)^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  have scaled : x^59*(n:ℝ)^(t+1)≤((M*D^64:ℕ):ℝ)^(t+1) := calc
    _ ≤ (x^64)^(t+1)*(M:ℝ)^(t+1) := mul_le_mul ampl
      (pow_le_pow_left₀ (Nat.cast_nonneg n) nr (t+1)) (by positivity) (by positivity)
    _ = _ := by dsimp only [x]; push_cast; rw [mul_pow,mul_comm]
  have integrated : x^59*z≤x^33 := by
    dsimp only [z]
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right scaled (abs_nonneg _)).trans err
  have cancelled : x^26*z≤1 := by
    apply (mul_le_mul_iff_right₀ (show 0<x^33 by positivity)).mp
    calc
      x^33*(x^26*z) = x^59*z := by ring
      _ ≤ _ := by simpa only [mul_one] using integrated
  have factors : (b:ℝ)^t*|v|≤x^24*x := mul_le_mul tBound vmax (abs_nonneg _) (by positivity)
  have zp : 0≤z := mul_nonneg (by positivity) (abs_nonneg _)
  rw [inv_eq_one_div,le_div_iff₀ xp,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0≤(b:ℝ)^t)]
  calc
    (n:ℝ)^(t+1)*((b:ℝ)^t*|h|*|v|)*x = ((b:ℝ)^t*|v|)*(z*x) := by dsimp only [z]; ring
    _ ≤ (x^24*x)*(z*x) := mul_le_mul_of_nonneg_right factors (mul_nonneg zp xp.le)
    _ = x^26*z := by ring
    _ ≤ _ := cancelled

end E138Regularity.Higher
