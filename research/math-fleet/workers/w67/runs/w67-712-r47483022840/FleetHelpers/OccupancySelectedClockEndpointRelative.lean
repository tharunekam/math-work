import Mathlib

namespace FleetHelpers.OccupancySelectedClockEndpointRelative

def signPoly (A D : ℝ) (e f : ℕ) (v : ℝ) : ℝ :=
  2 * (e : ℝ) * (1 - D * v^f) - (f : ℝ) * (1 - A * v^e)

def signSlope (A D : ℝ) (e f : ℕ) (v : ℝ) : ℝ :=
  -(2 * (e : ℝ) * D * ((f : ℝ) * v^(f-1))) +
    (f : ℝ) * A * ((e : ℝ) * v^(e-1))

theorem mul_pred_pow (v : ℝ) (n : ℕ) :
    v * ((n : ℝ) * v^(n-1)) = (n : ℝ) * v^n := by
  cases n with
  | zero => simp
  | succ n =>
      simp [pow_succ, mul_comm, mul_assoc]

theorem scaled_sign_slope (A D v : ℝ) (e f : ℕ) :
    v * signSlope A D e f v =
      (e : ℝ) * (f : ℝ) * (A*v^e-2*D*v^f) := by
  unfold signSlope
  calc
    _ = -(2 * (e : ℝ) * D * (v * ((f : ℝ) * v^(f-1)))) +
          (f : ℝ) * A * (v * ((e : ℝ) * v^(e-1))) := by ring
    _ = _ := by rw [mul_pred_pow, mul_pred_pow]; ring

theorem sign_slope_nonpos (A D v : ℝ) (e f : ℕ)
    (hv : 0 < v) (hC : 0 ≤ D*v^f) (hRC : A*v^e ≤ D*v^f) :
    signSlope A D e f v ≤ 0 := by
  have h := scaled_sign_slope A D v e f
  have hn : (e : ℝ) * (f : ℝ) * (A*v^e-2*D*v^f) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg e) (Nat.cast_nonneg f)) (by linarith)
  have hp : v * signSlope A D e f v ≤ 0 := h.trans_le hn
  by_contra! hpos
  exact (not_lt_of_ge hp) (mul_pos hv hpos)

theorem signPoly_hasDerivAt (A D v : ℝ) (e f : ℕ) :
    HasDerivAt (signPoly A D e f) (signSlope A D e f v) v := by
  have hD := ((hasDerivAt_id v).pow f).const_mul D
  have hA := ((hasDerivAt_id v).pow e).const_mul A
  have h1 := ((hasDerivAt_const v (1 : ℝ)).sub hD).const_mul (2*(e : ℝ))
  have h2 := ((hasDerivAt_const v (1 : ℝ)).sub hA).const_mul (f : ℝ)
  have h := h1.sub h2
  change HasDerivAt (signPoly A D e f)
    (2*(e : ℝ)*(0-D*((f : ℝ)*v^(f-1)*1)) -
      (f : ℝ)*(0-A*((e : ℝ)*v^(e-1)*1))) v at h
  have hs : 2*(e : ℝ)*(0-D*((f : ℝ)*v^(f-1)*1)) -
      (f : ℝ)*(0-A*((e : ℝ)*v^(e-1)*1)) = signSlope A D e f v := by
    unfold signSlope
    ring
  rw [hs] at h
  exact h

theorem exact_rank14_gap5_gain :
    (997680192473585146490812290019 : ℚ)/10^30 <
      997680192473585150153918150116/10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031112861604292245824 : ℚ)/10^30 <
      999165554031112862797623236671/10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockEndpointRelative
