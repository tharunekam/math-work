import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! The high-slope estimate uses a factorial ratio of period thirty.
The counterexample data come from Khai-Hoan Nguyen-Dang. -/
open Finset
open scoped BigOperators

namespace W854.FactorialPrimeBound

private theorem residues (t : ℕ) : t+t/30 ≤ 1+t/2+t/3+t/5 := by
  have check (r : ℕ) (h : r<30) : r ≤ 1+r/2+r/3+r/5 := by
    interval_cases r <;> decide
  have hr := check (t%30) (Nat.mod_lt _ (by decide))
  have eq : t=30*(t/30)+t%30 := by omega
  have e2 : t/2=15*(t/30)+(t%30)/2 := by omega
  have e3 : t/3=10*(t/30)+(t%30)/3 := by omega
  have e5 : t/5=6*(t/30)+(t%30)/5 := by omega
  omega

private theorem exchange (t a b : ℕ) : t/a/b=t/b/a := by
  simp only [Nat.div_div_eq_div_mul,Nat.mul_comm a b]

private theorem valuation_level (n d : ℕ) :
    30*n/d+n/d ≤ 1+15*n/d+10*n/d+6*n/d := by
  have h := residues (30*n/d)
  rw [exchange (30*n) d 30,exchange (30*n) d 2,exchange (30*n) d 3,exchange (30*n) d 5] at h
  simpa only [show 30*n/30=n by omega,show 30*n/2=15*n by omega,
    show 30*n/3=10*n by omega,show 30*n/5=6*n by omega] using h

set_option maxHeartbeats 1000000 in
theorem factorial_ratio_dvd (n : ℕ) :
    (30*n).factorial*n.factorial ∣ Chebyshev.lcmUpto (30*n)*(15*n).factorial*(10*n).factorial*(6*n).factorial := by
  have lp := Chebyshev.lcmUpto_pos (30*n)
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
  intro p hp
  let b := Nat.log p (30*n)+1
  have f (a : ℕ) (h : a ≤ 30*n) :
      a.factorial.factorization p = ∑ i ∈ Ico 1 b, a/p^i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right h).trans_lt (Nat.lt_succ_self _))
  have summed := Finset.sum_le_sum (s:=Ico 1 b) (fun i _ => valuation_level n (p^i))
  have size : (Ico 1 b).card = Nat.log p (30*n) := by simp [b]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,smul_eq_mul,size,mul_one] at summed
  have ln := Chebyshev.lcmUpto_ne_zero (30*n)
  have f15 := Nat.factorial_ne_zero (15*n)
  have f10 := Nat.factorial_ne_zero (10*n)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero (30*n)) (Nat.factorial_ne_zero n),
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero ln f15) f10) (Nat.factorial_ne_zero (6*n)),
    Nat.factorization_mul (mul_ne_zero ln f15) f10,Nat.factorization_mul ln f15]
  simp only [Finsupp.add_apply,Chebyshev.factorization_lcmUpto _ hp,
    f (30*n) (by omega),f n (by omega),f (15*n) (by omega),f (10*n) (by omega),f (6*n) (by omega)]
  exact summed

private theorem binomial_ratio (n : ℕ) :
    (30*n).choose (15*n)*(15*n).choose (5*n) ≤ Chebyshev.lcmUpto (30*n)*(6*n).choose n := by
  have lp := Chebyshev.lcmUpto_pos (30*n)
  have hf := Nat.le_of_dvd (show 0<Chebyshev.lcmUpto (30*n)*(15*n).factorial*
      (10*n).factorial*(6*n).factorial by positivity) (factorial_ratio_dvd n)
  have a := Nat.choose_mul_factorial_mul_factorial (show 15*n≤30*n by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show 5*n≤15*n by omega)
  have c := Nat.choose_mul_factorial_mul_factorial (show n≤6*n by omega)
  rw [show 30*n-15*n=15*n by omega] at a
  rw [show 15*n-5*n=10*n by omega] at b
  rw [show 6*n-n=5*n by omega] at c
  let K := (15*n).factorial*(10*n).factorial*(5*n).factorial*n.factorial
  have main : ((30*n).choose (15*n)*(15*n).choose (5*n))*K ≤
      (Chebyshev.lcmUpto (30*n)*(6*n).choose n)*K := calc
    _ = ((30*n).choose (15*n)*(15*n).factorial)*
        ((15*n).choose (5*n)*(5*n).factorial*(10*n).factorial)*n.factorial := by dsimp [K]; ac_rfl
    _ = (30*n).factorial*n.factorial := by rw [b,a]
    _ ≤ _ := hf
    _ = (Chebyshev.lcmUpto (30*n)*(6*n).choose n)*K := by rw [←c]; dsimp [K]; ac_rfl
  by_contra! bad
  exact (not_lt_of_ge main) (Nat.mul_lt_mul_of_pos_right bad (by dsimp [K]; positivity))

private theorem choose_blocks (a b q : ℕ) : (a.choose b)^q ≤ (a*q).choose (b*q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    apply (Nat.mul_le_mul_right (a.choose b) ih).trans
    apply Finset.single_le_sum (f:=fun ij : ℕ × ℕ => (a*q).choose ij.1*a.choose ij.2)
      (a:=(b*q,b)) (fun _ _ => Nat.zero_le _)
    simp

private theorem denominator (q : ℕ) : (192*q).choose (32*q)*5^(160*q) ≤ 6^(192*q) := by
  have mem : 32*q ∈ range (192*q+1) := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (s:=range (192*q+1)) (a:=32*q)
    (f:=fun k : ℕ => (1:ℕ)^k*5^(192*q-k)*(192*q).choose k) (fun _ _ => Nat.zero_le _) mem
  rw [←add_pow] at h
  simpa only [one_pow,one_mul,show 192*q-32*q=160*q by omega,show (1:ℕ)+5=6 by decide,
    Nat.mul_comm ((192*q).choose (32*q))] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block_constant :
    2^1266*6^192 ≤ (960:ℕ).choose 480*(480:ℕ).choose 160*5^160 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 480 ≤ 960),
      Nat.choose_eq_factorial_div_factorial (by decide : 160 ≤ 480)]
  decide +kernel

theorem block_lcm (q : ℕ) : 2^(1266*q) ≤ Chebyshev.lcmUpto (960*q) := by
  have scaled := Nat.pow_le_pow_left block_constant q
  simp only [mul_pow,←pow_mul] at scaled
  have a := choose_blocks 960 480 q
  have b := choose_blocks 480 160 q
  have c := binomial_ratio (32*q)
  norm_num only [←Nat.mul_assoc,Nat.reduceMul] at c
  have main : 2^(1266*q)*6^(192*q) ≤ Chebyshev.lcmUpto (960*q)*6^(192*q) := calc
    _ ≤ _ := scaled
    _ ≤ ((960*q).choose (480*q)*(480*q).choose (160*q))*5^(160*q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
    _ ≤ (Chebyshev.lcmUpto (960*q)*(192*q).choose (32*q))*5^(160*q) := Nat.mul_le_mul_right _ c
    _ = Chebyshev.lcmUpto (960*q)*((192*q).choose (32*q)*5^(160*q)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (denominator q)
  by_contra! bad
  exact (not_lt_of_ge main) (Nat.mul_lt_mul_of_pos_right bad (by positivity))

theorem block_count (q : ℕ) (upper : 960*q ≤ 2^46) : 1266*q ≤ 46*Nat.primeCounting (960*q) := by
  let n := 960*q
  have cap : Chebyshev.lcmUpto n ≤ (2:ℕ)^(46*Nat.primeCounting n) := calc
    _ = ∏ p ∈ n.primesLE, p^(Nat.log p n) := Chebyshev.lcmUpto_eq_prod_pow_log n
    _ ≤ ∏ _p ∈ n.primesLE, (2:ℕ)^46 := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨small,prime⟩ := Nat.mem_primesLE.mp hp
      have pos := prime.pos
      exact (Nat.pow_log_le_self p (x:=n) (by omega : n≠0)).trans upper
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting,pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((block_lcm q).trans cap)

theorem high_thirtyfive {m : ℕ} (top : m<1748116320732) :
    m ≤ Nat.primeCounting' (35*(m+1322164)-20868473) := by
  let n := 35*(m+1322164)-20868474
  let q := n/960
  have lower : 960*q ≤ n := by dsimp [q]; omega
  have bound : 960*q ≤ 70368744177664 := by dsimp [q,n]; omega
  have rank := block_count q bound
  have budget : 46*m ≤ 1266*q := by dsimp [q,n]; omega
  have h : m ≤ Nat.primeCounting n :=
    (show m ≤ Nat.primeCounting (960*q) by omega).trans (Nat.monotone_primeCounting lower)
  simpa only [n,show 35*(m+1322164)-20868474 = (35*(m+1322164)-20868473)-1 by omega,
    Nat.primeCounting_sub_one] using h

theorem high_all {k m : ℕ} (slope : 35≤k) (top : m<1748116320732) :
    m ≤ Nat.primeCounting' (k*(m+1322164)-20868473) :=
  (high_thirtyfive top).trans (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right (m+1322164) slope) 20868473))

end W854.FactorialPrimeBound

#print axioms W854.FactorialPrimeBound.factorial_ratio_dvd
#print axioms W854.FactorialPrimeBound.block_lcm
#print axioms W854.FactorialPrimeBound.block_count
#print axioms W854.FactorialPrimeBound.high_all
