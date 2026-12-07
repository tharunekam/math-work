import W854FactorialPrimeBound
import W854AnchoredHigh

/-! The five exact W844 prime counts improve the factorial-ratio slope bound to 34. -/
namespace W854.FactorialAnchors

private theorem log_bound {n e : ℕ} (pos : 0<n) (power : n^64 ≤ 2^e) :
    64*Real.log (n:ℝ) ≤ (e:ℝ)*Real.log 2 := by
  have rhs : (n:ℝ)^64 ≤ (2:ℝ)^e := by exact_mod_cast power
  have np : (0:ℝ)<(n:ℝ) := by exact_mod_cast pos
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (pow_pos np 64) rhs

private theorem block_log (n : ℕ) :
    (1266*((n/960:ℕ):ℝ))*Real.log 2 ≤ Chebyshev.psi n := by
  let q := n/960
  have up : 960*q ≤ n := by dsimp [q]; omega
  have val : (2:ℝ)^(1266*q) ≤ (Chebyshev.lcmUpto (960*q):ℝ) := by
    exact_mod_cast W854.FactorialPrimeBound.block_lcm q
  have lg := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) (1266*q)) val
  rw [Real.log_pow,←Chebyshev.psi_eq_log_lcmUpto] at lg
  have order : ((960*q:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast up
  simpa only [q,Nat.cast_mul,Nat.cast_ofNat] using lg.trans (Chebyshev.psi_mono order)

private theorem fractional_count {n e : ℕ} (pos : 0<n) (power : n^64 ≤ 2^e) :
    64*1266*(n/960) ≤ e*Nat.primeCounting n := by
  have left := block_log n
  have right := Chebyshev.psi_le_primeCounting_mul_log n
  have a := mul_le_mul_of_nonneg_left (left.trans right) (show (0:ℝ)≤64 by norm_num)
  have b := mul_le_mul_of_nonneg_left (log_bound pos power) (Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting n))
  have c : (64*1266*((n/960:ℕ):ℝ))*Real.log 2 ≤ ((e:ℝ)*(Nat.primeCounting n:ℝ))*Real.log 2 := by
    nlinarith only [a,b]
  have d : 64*1266*((n/960:ℕ):ℝ) ≤ (e:ℝ)*(Nat.primeCounting n:ℝ) := by
    by_contra! bad
    exact (not_lt_of_ge c) (mul_lt_mul_of_pos_right bad (Real.log_pos (show (1:ℝ)<2 by norm_num)))
  exact_mod_cast d

private theorem factor_theta_budget {n : ℕ} (pos : 0<n) (root : n ≤ 7709474^2)
    (power : n^64 ≤ 2^2929) :
    (64*1266*((n/960:ℕ):ℝ))*Real.log 2 ≤
      64*Chebyshev.theta n+(45162098692:ℝ)*Real.log 2 := by
  have left := block_log n
  have np : (1:ℝ)≤(n:ℝ) := by exact_mod_cast pos
  have diff := Chebyshev.psi_sub_theta_le np
  have lg := log_bound pos power
  have root' : Real.sqrt (n:ℝ) ≤ 7709474 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by exact_mod_cast root⟩
  have r := (mul_le_mul_of_nonneg_left lg (Real.sqrt_nonneg (n:ℝ))).trans
    (mul_le_mul_of_nonneg_right root' (mul_nonneg (by norm_num)
      (Real.log_pos (show (1:ℝ)<2 by norm_num)).le))
  norm_num only [Nat.cast_ofNat] at r
  nlinarith only [left,diff,r]

set_option maxHeartbeats 1500000 in
theorem five_factor_budget {n : ℕ} (start : 30110134441897 ≤ n) (end_n : n ≤ 59435978989956) :
    64*1266*(n/960)+105310349435416 ≤ 2929*Nat.primeCounting n+45162098692 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := W844AllEndpoints.exact_counts
  have b0 := W854.AnchoredHigh.theta_band (a := 0) (b := 28006150079) (d := 64) (e := 2222) (by decide) (by decide +kernel)
  have b1 := W854.AnchoredHigh.theta_band (a := 28006150079) (b := 204778727327) (d := 64) (e := 2405) (by decide) (by decide +kernel)
  have b2 := W854.AnchoredHigh.theta_band (a := 204778727327) (b := 555157672301) (d := 64) (e := 2497) (by decide) (by decide +kernel)
  have b3 := W854.AnchoredHigh.theta_band (a := 555157672301) (b := 11092009835083) (d := 64) (e := 2774) (by decide) (by decide +kernel)
  have b4 := W854.AnchoredHigh.theta_band (a := 11092009835083) (b := 30110134441897) (d := 64) (e := 2866) (by decide) (by decide +kernel)
  have power : (n+1)^64 ≤ 2^2929 :=
    (Nat.pow_le_pow_left (by omega : n+1 ≤ 59435978989957) 64).trans (by decide +kernel)
  have bn := W854.AnchoredHigh.theta_band (a := 30110134441897) (b := n) (d := 64) (e := 2929) start
    ((Nat.pow_le_pow_left (Nat.le_succ n) 64).trans power)
  have lower := factor_theta_budget (n := n) (by omega)
    (end_n.trans (by decide : 59435978989956 ≤ 7709474^2))
    ((Nat.pow_le_pow_left (Nat.le_succ n) 64).trans power)
  rw [h1] at b0
  rw [h1,h2] at b1
  rw [h2,h3] at b2
  rw [h3,h4] at b3
  rw [h4,h5] at b4
  rw [h5] at bn
  have p0 : Nat.primeCounting 0 = 0 := by decide
  rw [p0] at b0
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Chebyshev.theta_zero,mul_zero,zero_mul,add_zero,zero_add] at b0 b1 b2 b3 b4 bn lower
  have log_bound : (64*1266*((n/960:ℕ):ℝ)+105310349435416)*Real.log 2 ≤
      (2929*(Nat.primeCounting n:ℝ)+45162098692)*Real.log 2 := by
    nlinarith only [b0,b1,b2,b3,b4,bn,lower]
  have unweighted : 64*1266*((n/960:ℕ):ℝ)+105310349435416 ≤ 2929*(Nat.primeCounting n:ℝ)+45162098692 := by
    by_contra! opp
    exact (not_lt_of_ge log_bound)
      (mul_lt_mul_of_pos_right opp (Real.log_pos (show (1:ℝ)<2 by norm_num)))
  exact_mod_cast unweighted


theorem high_thirtyfour {m : ℕ} (top : m<1748116320732) :
    m ≤ Nat.primeCounting' (34*(m+1322164)-20868473) := by
  let n := 34*(m+1322164)-20868474
  have arg : n+20868474=34*(m+1322164) := by dsimp [n]; omega
  have rank : m ≤ Nat.primeCounting n := by
    by_cases small : n ≤ 30110134441897
    · have power : n^64 ≤ 2^2866 := (Nat.pow_le_pow_left small 64).trans (by decide +kernel)
      have h := fractional_count (by omega : 0<n) power
      omega
    · have h := five_factor_budget (by omega : 30110134441897 ≤ n) (by omega)
      omega
  simpa only [n,show 34*(m+1322164)-20868474 = (34*(m+1322164)-20868473)-1 by omega,
    Nat.primeCounting_sub_one] using rank

theorem high_all {k m : ℕ} (slope : 34≤k) (top : m<1748116320732) :
    m ≤ Nat.primeCounting' (k*(m+1322164)-20868473) :=
  (high_thirtyfour top).trans (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right (m+1322164) slope) 20868473))

end W854.FactorialAnchors

#print axioms W854.FactorialAnchors.five_factor_budget
#print axioms W854.FactorialAnchors.high_all
