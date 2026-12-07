import ChebyshevConvolution

namespace Fleet687.ChebyshevStep

private theorem log_choose (n k : ℕ) (hk : k ≤ n) :
    Real.log (n.choose k:ℝ) = Real.log (n.factorial:ℝ) - Real.log (k.factorial:ℝ) -
      Real.log ((n-k).factorial:ℝ) := by
  have pos : 0<(n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h := congrArg (fun t : ℕ => Real.log (t:ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
  simp only [Nat.cast_mul,Real.log_mul (by positivity : (n.choose k:ℝ)*(k.factorial:ℝ)≠0)
    (by positivity : ((n-k).factorial:ℝ)≠0),Real.log_mul pos.ne' (by positivity : (k.factorial:ℝ)≠0)] at h
  linarith only [h]

theorem logarithmic_step (m : ℕ) :
    Chebyshev.psi (30*(m:ℝ)) ≤ 29*m+Chebyshev.psi (5*(m:ℝ)) := by
  let A := (30*m).choose (15*m)
  let B := (15*m).choose (10*m)
  let C := (6*m).choose m
  have ap : (0:ℝ)<A := by exact_mod_cast Nat.choose_pos (by omega : 15*m≤30*m)
  have bp : (0:ℝ)<B := by exact_mod_cast Nat.choose_pos (by omega : 10*m≤15*m)
  have cp : (0:ℝ)<C := by exact_mod_cast Nat.choose_pos (by omega : m≤6*m)
  have positivity_bound : (A:ℝ)*B ≤ C*((2:ℝ)^19*3^14)^m := by exact_mod_cast ratio_bound m
  have compare := Real.log_le_log (mul_pos ap bp) positivity_bound
  rw [Real.log_mul ap.ne' bp.ne',Real.log_mul cp.ne' (by positivity),
      Real.log_pow,Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at compare
  have a := log_choose (30*m) (15*m) (by omega)
  have b := log_choose (15*m) (10*m) (by omega)
  have c := log_choose (6*m) m (by omega)
  rw [show 30*m-15*m=15*m by omega] at a
  rw [show 15*m-10*m=5*m by omega] at b
  rw [show 6*m-m=5*m by omega] at c
  change Real.log (A:ℝ) = _ at a
  change Real.log (B:ℝ) = _ at b
  change Real.log (C:ℝ) = _ at c
  have shell := psi_shell m
  rw [staircase_sum] at shell
  push_cast at shell
  have major := mul_le_mul_of_nonneg_left factorial_log_constant (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [shell,a,b,c,compare,major]

private theorem psi_le_square (n : ℕ) : Chebyshev.psi n ≤ (n:ℝ)^2 := by
  by_cases zero : n=0
  · simp [zero]
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  have bound : n.lcmUpto ≤ n^n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) (Nat.lcmUpto_dvd_factorial n)).trans (Nat.factorial_le_pow n)
  have compare := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n : (0:ℝ)<n.lcmUpto)
    (by exact_mod_cast bound : (n.lcmUpto:ℝ)≤(n:ℝ)^n)
  rw [Real.log_pow] at compare
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have logarithm := Real.log_le_sub_one_of_pos pos
  nlinarith only [compare,mul_le_mul_of_nonneg_left logarithm pos.le,pos.le]

/-- An explicit elementary version with a coefficient strictly smaller than log 4. -/
theorem theta_linear (x : ℝ) (hx : 0 ≤ x) : Chebyshev.theta x ≤ (7/6)*x+6100^2 := by
  have mono : Monotone (fun n : ℕ => Chebyshev.psi n) :=
    fun _ _ le => Chebyshev.psi_mono (by exact_mod_cast le)
  have point := recurrence_bound (fun n : ℕ => Chebyshev.psi n) mono
    (fun n _ => psi_le_square n) (fun m => by simpa only [Nat.cast_mul,Nat.cast_ofNat] using logarithmic_step m)
    ⌊x⌋₊
  have natural := Nat.floor_le hx
  have floor := Chebyshev.psi_eq_psi_coe_floor x
  calc
    _ ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
    _ = Chebyshev.psi ⌊x⌋₊ := floor
    _ ≤ _ := point.trans (by linarith only [natural])

theorem theta_large {x : ℝ} (hx : 2^128 ≤ x) : Chebyshev.theta x ≤ (701/600)*x := by
  have pos : 0 ≤ x := (by norm_num : (0:ℝ)≤2^128).trans hx
  have bound := theta_linear x pos
  linarith only [hx,bound]

end Fleet687.ChebyshevStep

#print axioms Fleet687.ChebyshevStep.logarithmic_step
#print axioms Fleet687.ChebyshevStep.theta_linear
#print axioms Fleet687.ChebyshevStep.theta_large
