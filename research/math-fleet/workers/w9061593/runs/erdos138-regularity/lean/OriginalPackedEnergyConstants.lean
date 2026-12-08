import OriginalPackedRealEnergy

namespace E138Regularity.Higher
open Finset Complex
open scoped BigOperators

/-- A Bertrand host of size at most four times the support length turns
the actual normalized window measure into a degree-only denominator. -/
theorem packed_real_energy_uniform {d W p:ℕ} (side:0<W) (bounded:p≤4*((d+2)*W))
    (primeSize:0<p) {β E:ℝ} (positive:0≤β)
    (bound:(((W:ℝ)/(p:ℝ))^(2*(d+2))*((β/(4:ℝ)^(d+1))/2))^(2^(d+2):ℕ)≤
      (2:ℝ)^(2^(d+2):ℕ)*E) :
    ((1/(4*((d+2:ℕ):ℝ)))^(2*(d+2))*(β/(4:ℝ)^(d+1))/4)^(2^(d+2):ℕ)≤E := by
  let m:ℝ:=(d+2:ℕ)
  let N:ℕ:=2^(d+2)
  let A:ℝ:=(1/(4*m))^(2*(d+2))
  let B:ℝ:=β/(4:ℝ)^(d+1)
  have hz:(0:ℝ)<p:=by exact_mod_cast primeSize
  have mz:0<m:=by dsimp [m];positivity
  have h : (p:ℝ)≤(4*m)*(W:ℝ):=by
    have t:(p:ℝ)≤4*(((d+2:ℕ):ℝ)*(W:ℝ)):=by exact_mod_cast bounded
    dsimp [m];linarith
  have ratio:1/(4*m)≤(W:ℝ)/(p:ℝ):=by
    apply (div_le_div_iff₀ (by positivity) hz).mpr
    simpa [mul_comm,mul_left_comm,mul_assoc] using h
  have scaled:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio (2*(d+2)))
    (by positivity : (0:ℝ)≤B/2)
  have stage : (A*(B/2))^N≤(2:ℝ)^N*E:=
    (pow_le_pow_left₀ (by dsimp [A,B];positivity) scaled N).trans bound
  have identity : (2:ℝ)^N*(A*B/4)^N=(A*(B/2))^N := by
    rw [←mul_pow];congr 1;ring
  change (A*B/4)^N≤E
  by_contra! bad
  have strict:=mul_lt_mul_of_pos_left bad (by positivity : 0<(2:ℝ)^N)
  rw [identity] at strict
  linarith

/-- The true quartic real window loses at most 640 binary exponents
outside the 16th power of the genuine trilinear Fourier amplitude. -/
theorem original_quartic_energy_constant {β E:ℝ}
    (h:((1/(4*(4:ℝ)))^(2*4:ℕ)*(β/(4:ℝ)^3)/4)^(2^4:ℕ)≤E) :
    β^16/(2:ℝ)^640≤E := by
  apply le_trans _ h
  norm_num <;> ring_nf <;> norm_num

/-- Using the exact 1/12 window density gives a cubic real loss below
221 binary exponents outside the eighth power of the biaffine signal. -/
theorem original_cubic_energy_constant {β E:ℝ} (positive:0≤β)
    (h:((1/(4*(3:ℝ)))^(2*3:ℕ)*(β/(4:ℝ)^2)/4)^(2^3:ℕ)≤E) :
    β^8/(2:ℝ)^221≤E := by
  apply le_trans _ h
  have coeff : (1:ℝ)/2^221≤((1/12)^6/4^2/4)^8 := by norm_num
  have mult:=mul_le_mul_of_nonneg_left coeff (pow_nonneg positive 8)
  convert mult using 1 <;> ring

end E138Regularity.Higher
