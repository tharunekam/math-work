import Packets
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


theorem logarithmic_packet_step (m : ℕ) :
    Chebyshev.psi ((960*m:ℕ):ℝ) ≤ 888*(m:ℝ)+Chebyshev.psi ((160*m:ℕ):ℝ) := by
  let N := 32*m
  let A := (30*N).choose (15*N)
  let B := (15*N).choose (10*N)
  let C := (6*N).choose N
  have ap : (0:ℝ)<A := by exact_mod_cast Nat.choose_pos (by omega : 15*N≤30*N)
  have bp : (0:ℝ)<B := by exact_mod_cast Nat.choose_pos (by omega : 10*N≤15*N)
  have cp : (0:ℝ)<C := by exact_mod_cast Nat.choose_pos (by omega : N≤6*N)
  have scaled : (A:ℝ)*B ≤ C*(2:ℝ)^(1280*m) := by exact_mod_cast ratio_32_packets m
  have compare := Real.log_le_log (mul_pos ap bp) scaled
  rw [Real.log_mul ap.ne' bp.ne',Real.log_mul cp.ne' (by positivity),Real.log_pow] at compare
  have a := log_choose (30*N) (15*N) (by omega)
  have b := log_choose (15*N) (10*N) (by omega)
  have c := log_choose (6*N) N (by omega)
  rw [show 30*N-15*N=15*N by omega] at a
  rw [show 15*N-10*N=5*N by omega] at b
  rw [show 6*N-N=5*N by omega] at c
  change Real.log (A:ℝ) = _ at a
  change Real.log (B:ℝ) = _ at b
  change Real.log (C:ℝ) = _ at c
  have shell := psi_shell N
  rw [staircase_sum] at shell
  have coeff : 1280*Real.log 2 ≤ 888 := by linarith only [Real.log_two_lt_d9]
  have bound := mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg (α:=ℝ) m)
  push_cast at compare
  rw [show 960*m=30*N by dsimp only [N]; omega,show 160*m=5*N by dsimp only [N]; omega]
  linarith only [shell,a,b,c,compare,bound]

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


private theorem psi_packet_linear (n : ℕ) :
    Chebyshev.psi (n:ℝ) ≤ (10/9)*(n:ℝ)+2000000^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<2000000
    · have cut : (n:ℝ)≤2000000 := by exact_mod_cast small.le
      have square := pow_le_pow_left₀ (Nat.cast_nonneg n) cut 2
      linarith only [psi_le_square n,square,Nat.cast_nonneg (α:=ℝ) n]
    · let m := (n+959)/960
      have lo : n≤960*m := by dsimp only [m]; omega
      have hi : 960*m≤n+959 := by dsimp only [m]; omega
      have rec := ih (160*m) (by omega)
      have shell := (Chebyshev.psi_mono (by exact_mod_cast lo : (n:ℝ)≤((960*m:ℕ):ℝ))).trans
        (logarithmic_packet_step m)
      have hiReal : 960*(m:ℝ)≤n+959 := by exact_mod_cast hi
      have enough : (2000000:ℝ)≤n := by exact_mod_cast (Nat.le_of_not_gt small)
      push_cast at rec shell
      linarith only [shell,rec,hiReal,enough]

/-- The Chebyshev upper constant from the finite Vandermonde packet. -/
theorem theta_packet_linear (x : ℝ) (hx : 0≤x) :
    Chebyshev.theta x ≤ (10/9)*x+2000000^2 := by
  have point := psi_packet_linear ⌊x⌋₊
  have floor := Nat.floor_le hx
  calc
    _ ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
    _ = Chebyshev.psi ⌊x⌋₊ := Chebyshev.psi_eq_psi_coe_floor x
    _ ≤ _ := point.trans (by linarith only [floor])

theorem theta_packet_large {x : ℝ} (hx : 2^128 ≤ x) :
    Chebyshev.theta x ≤ (11112/10000)*x := by
  have positive : 0≤x := (by norm_num : (0:ℝ)≤2^128).trans hx
  have point := theta_packet_linear x positive
  linarith only [hx,point]

end Fleet687.ChebyshevStep

#print axioms Fleet687.ChebyshevStep.logarithmic_packet_step
#print axioms Fleet687.ChebyshevStep.theta_packet_linear
#print axioms Fleet687.ChebyshevStep.theta_packet_large
