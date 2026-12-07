import W844AllEndpoints
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Five original checked absolute prime counts supply the lower thresholds in a
piecewise bound for Chebyshev's theta function. The 45-slope argument and index
bound are the original counterexample data from Khai-Hoan Nguyen-Dang. -/
open scoped BigOperators
namespace W854.AnchoredHigh

private theorem weighted_log {x d e : ℕ} (positive : 0 < x) (power : x^d ≤ 2^e) :
    (d : ℝ)*Real.log (x : ℝ) ≤ (e : ℝ)*Real.log 2 := by
  have pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast positive
  have real_power : (x : ℝ)^d ≤ (2:ℝ)^e := by exact_mod_cast power
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos pos d) real_power

theorem theta_band {a b d e : ℕ} (order : a ≤ b) (size : b^d ≤ 2^e) :
    (d:ℝ)*Chebyshev.theta b + (Nat.primeCounting a:ℝ)*((e:ℝ)*Real.log 2) ≤
      (d:ℝ)*Chebyshev.theta a + (Nat.primeCounting b:ℝ)*((e:ℝ)*Real.log 2) := by
  classical
  let S := b.primesLE \ a.primesLE
  have sub : a.primesLE ⊆ b.primesLE := by
    intro p hp
    obtain ⟨small,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨small.trans order,prime⟩
  have plus : S.card + a.primeCounting = b.primeCounting := by
    simpa only [S,Nat.primesLE_card_eq_primeCounting] using Finset.card_sdiff_add_card_eq_card sub
  have counts : (S.card:ℝ) + (a.primeCounting:ℝ) = (b.primeCounting:ℝ) := by exact_mod_cast plus
  have weighted_counts := congrArg (fun t : ℝ => t*((e:ℝ)*Real.log 2)) counts
  have sum : (∑ p ∈ S, Real.log (p:ℝ)) + Chebyshev.theta a = Chebyshev.theta b := by
    simpa only [S,Chebyshev.theta_eq_sum_primesLE_log] using
      Finset.sum_sdiff (f := fun p : ℕ => Real.log (p:ℝ)) sub
  have weighted_sum := congrArg (fun t : ℝ => (d:ℝ)*t) sum
  have cap : (d:ℝ)*(∑ p ∈ S, Real.log (p:ℝ)) ≤ (S.card:ℝ)*((e:ℝ)*Real.log 2) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ S, (e:ℝ)*Real.log 2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨bp,_⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨small,prime⟩ := Nat.mem_primesLE.mp bp
        exact weighted_log prime.pos ((Nat.pow_le_pow_left small d).trans size)
      _ = _ := by simp [nsmul_eq_mul]
  dsimp only at weighted_counts weighted_sum
  nlinarith only [weighted_counts,weighted_sum,cap]

private theorem theta_lower_budget {n d e r : ℕ} (pos : 0 < n) (root : n ≤ r^2)
    (power : (n+1)^d ≤ 2^e) :
    (d:ℝ)*(n:ℝ)*Real.log 2 ≤ (d:ℝ)*Chebyshev.theta n +
      ((2*(r:ℝ)+1)*(e:ℝ))*Real.log 2 := by
  have main := Chebyshev.theta_ge n
  have log_succ : (d:ℝ)*Real.log ((n:ℝ)+1) ≤ (e:ℝ)*Real.log 2 := by
    simpa only [Nat.cast_add,Nat.cast_one] using weighted_log (Nat.zero_lt_succ n) power
  have log_val := weighted_log pos ((Nat.pow_le_pow_left (Nat.le_succ n) d).trans power)
  have size : Real.sqrt (n:ℝ) ≤ (r:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast root⟩
  have sqrt_nonneg := Real.sqrt_nonneg (n:ℝ)
  have l2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have herror : Real.sqrt (n:ℝ)*((d:ℝ)*Real.log (n:ℝ)) ≤ (r:ℝ)*((e:ℝ)*Real.log 2) :=
    (mul_le_mul_of_nonneg_left log_val sqrt_nonneg).trans
      (mul_le_mul_of_nonneg_right size (mul_nonneg (Nat.cast_nonneg _) l2.le))
  have scaled := mul_le_mul_of_nonneg_left main (Nat.cast_nonneg (α:=ℝ) d)
  nlinarith only [scaled,log_succ,herror]


theorem dyadic_lower {x m e : ℕ} (large : 1 < x) (magnitude : x+1 ≤ 2^e)
    (budget : (m+1)*e ≤ x) : m ≤ Nat.primeCounting x := by
  have hx : (1:ℝ) < (x:ℝ) := by exact_mod_cast large
  have lp := Real.log_pos hx
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have le : Real.log ((x:ℝ)+1) ≤ (e:ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast magnitude
  have lx : Real.log (x:ℝ) ≤ Real.log ((x:ℝ)+1) :=
    Real.log_le_log (by positivity) (by linarith)
  have mult := mul_le_mul_of_nonneg_left (lx.trans le) (Nat.cast_nonneg (α:=ℝ) m)
  have rb : ((m:ℝ)+1)*(e:ℝ) ≤ (x:ℝ) := by exact_mod_cast budget
  have scaled := mul_le_mul_of_nonneg_right rb l2.le
  have need : (m:ℝ)*Real.log (x:ℝ) ≤ (x:ℝ)*Real.log 2 - Real.log ((x:ℝ)+1) := by
    nlinarith only [le,mult,scaled]
  exact_mod_cast ((le_div_iff₀ lp).mpr need).trans (Chebyshev.pi_ge x)


theorem five_count_budget {n : ℕ} (start : 30110134441897 ≤ n) (end_n : n ≤ 78665273061801) :
    64*n+131405782994624 ≤ 2955*Nat.primeCounting n+52417831905 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := W844AllEndpoints.exact_counts
  have b0 := theta_band (a := 0) (b := 28006150079) (d := 64) (e := 2222) (by decide) (by decide +kernel)
  have b1 := theta_band (a := 28006150079) (b := 204778727327) (d := 64) (e := 2405) (by decide) (by decide +kernel)
  have b2 := theta_band (a := 204778727327) (b := 555157672301) (d := 64) (e := 2497) (by decide) (by decide +kernel)
  have b3 := theta_band (a := 555157672301) (b := 11092009835083) (d := 64) (e := 2774) (by decide) (by decide +kernel)
  have b4 := theta_band (a := 11092009835083) (b := 30110134441897) (d := 64) (e := 2866) (by decide) (by decide +kernel)
  have power : (n+1)^64 ≤ 2^2955 :=
    (Nat.pow_le_pow_left (by omega : n+1 ≤ 78665273061802) 64).trans (by decide +kernel)
  have bn := theta_band (a := 30110134441897) (b := n) (d := 64) (e := 2955) start
    ((Nat.pow_le_pow_left (Nat.le_succ n) 64).trans power)
  have lower := theta_lower_budget (n := n) (d := 64) (e := 2955) (r := 8869345)
    (by omega) (end_n.trans (by decide)) power
  rw [h1] at b0
  rw [h1,h2] at b1
  rw [h2,h3] at b2
  rw [h3,h4] at b3
  rw [h4,h5] at b4
  rw [h5] at bn
  have p0 : Nat.primeCounting 0 = 0 := by decide
  rw [p0] at b0
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Chebyshev.theta_zero,mul_zero,zero_mul,add_zero,zero_add] at b0 b1 b2 b3 b4 bn lower
  have log_bound : (64*(n:ℝ)+131405782994624)*Real.log 2 ≤
      (2955*(Nat.primeCounting n:ℝ)+52417831905)*Real.log 2 := by
    nlinarith only [b0,b1,b2,b3,b4,bn,lower]
  have unweighted : 64*(n:ℝ)+131405782994624 ≤ 2955*(Nat.primeCounting n:ℝ)+52417831905 := by
    by_contra! opp
    exact (not_lt_of_ge log_bound)
      (mul_lt_mul_of_pos_right opp (Real.log_pos (show (1:ℝ)<2 by norm_num)))
  exact_mod_cast unweighted

theorem high_fortyfive {m : ℕ} (top : m < 1748116320732) :
    m ≤ Nat.primeCounting' (45*(m+1322164)-20868473) := by
  let n := 45*(m+1322164)-20868473-1
  have arg : n+20868474=45*(m+1322164) := by dsimp [n]; omega
  have whole : m ≤ Nat.primeCounting n := by
    by_cases small : n+1 ≤ 2^45
    · apply dyadic_lower (e := 45) (by omega) small
      omega
    · have big : 30110134441897 ≤ n := by
        change ¬ n+1 ≤ 35184372088832 at small
        omega
      have budget := five_count_budget big (by omega)
      omega
  simpa only [n,Nat.primeCounting_sub_one] using whole

theorem high_all {k m : ℕ} (slope : 45 ≤ k) (top : m < 1748116320732) :
    m ≤ Nat.primeCounting' (k*(m+1322164)-20868473) :=
  (high_fortyfive top).trans (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right (m+1322164) slope) 20868473))

end W854.AnchoredHigh

#print axioms W854.AnchoredHigh.theta_band
#print axioms W854.AnchoredHigh.five_count_budget
#print axioms W854.AnchoredHigh.high_all
