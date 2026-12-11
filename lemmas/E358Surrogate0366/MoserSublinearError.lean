import MoserLengthSandwich
import Mathlib.NumberTheory.Chebyshev

namespace Erdos358PrimeBlocks

open Finset Filter

/-- Chebyshev's upper bound implies that any prescribed linear function of
the prime index is eventually a lower bound for the prime itself. -/
theorem eventually_large_prime_index (B : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, K≤n → B*n ≤ Nat.nth Nat.Prime n := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  let c := Real.log 4+1
  have cpos : 0<c := by dsimp [c]; linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  obtain ⟨K,hK⟩ := exists_nat_gt (max R (Real.exp ((B:ℝ)*c+1)))
  refine ⟨K,fun n hn => ?_⟩
  let p := Nat.nth Nat.Prime n
  have index : n≤p := by have t:=Nat.add_two_le_nth_prime n; change n≤Nat.nth Nat.Prime n; omega
  have floor : (K:ℝ)≤p := by exact_mod_cast hn.trans index
  have rp : R≤(p:ℝ) := (le_max_left _ _).trans (hK.le.trans floor)
  have ep : Real.exp ((B:ℝ)*c+1)≤p := (le_max_right _ _).trans (hK.le.trans floor)
  have logp := Real.log_le_log (Real.exp_pos _) ep
  rw [Real.log_exp] at logp
  have lp : 0<Real.log p := by nlinarith only [logp,mul_nonneg (Nat.cast_nonneg B) cpos.le]
  have ch : (Nat.primeCounting p:ℝ) ≤ c*p/Real.log p := by
    simpa only [Nat.floor_natCast,c] using hR (p:ℝ) rp
  have rank : n≤Nat.primeCounting p := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    have id : Nat.primeCounting' p=n := Nat.primeCounting'_nth_eq n
    rw [←id]
    exact Nat.monotone_primeCounting' (Nat.le_succ p)
  have rankR : (n:ℝ)≤Nat.primeCounting p := by exact_mod_cast rank
  have upper := (le_div_iff₀ lp).mp (rankR.trans ch)
  have low := mul_le_mul_of_nonneg_left logp (Nat.cast_nonneg n)
  have h : c*((B:ℝ)*n)≤c*p := by
    nlinarith only [upper,low,(show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n)]
  exact_mod_cast (le_of_mul_le_mul_left h cpos)

/-- The prefix sum of odd primes eventually dominates every constant times
the square of its length. This avoids invoking the prime number theorem. -/
theorem prefix_superquadratic (M : ℕ) :
    ∃ K : ℕ, ∀ j : ℕ, K≤j → M*(j*j)≤total j := by
  obtain ⟨L,hL⟩ := eventually_large_prime_index (9*M)
  refine ⟨2*(L+1),fun j hj => ?_⟩
  let m:=j/2
  have jm : 2*m≤j := by dsimp [m]; omega
  have ml : L ≤ m := by dsimp [m]; omega
  have scale : j≤3*m := by dsimp [m]; omega
  let p:=Nat.nth Nat.Prime m
  have pl : 9*M*m≤p := hL m ml
  have pair : M*(j*j) ≤ M*((3*m)*(3*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul scale scale)
  have rect : M*(j*j)≤(j-m)*p := calc
    M*(j*j) ≤ M*((3*m)*(3*m)) := pair
    _ = m*(9*M*m) := by ring
    _ ≤ (j-m)*p := Nat.mul_le_mul (by omega) pl
  have add : total j = total m + ∑ i ∈ range (j-m), Nat.nth Nat.Prime (m+i+1) := by
    have e := sum_range_add (f:=fun i => Nat.nth Nat.Prime (i+1)) m (j-m)
    simpa only [Nat.add_sub_of_le (by omega : m≤j),total,Nat.add_assoc] using e
  have entries : (j-m)*p ≤ ∑ i ∈ range (j-m), Nat.nth Nat.Prime (m+i+1) := by
    calc
      (j-m)*p = ∑ _i ∈ range (j-m), p := by simp
      _ ≤ _ := sum_le_sum (fun i _ => Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : m ≤ m+i+1))
  omega

private theorem prefix_ge_index (k : ℕ) : k≤total k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have pos := (Nat.prime_nth_prime (k+1)).pos
    have e : total (k+1)=total k+Nat.nth Nat.Prime (k+1) := by simp [total,sum_range_succ]
    omega

private theorem exists_cap (x : ℕ) : ∃ j : ℕ, x≤total (j+1) :=
  ⟨x,(Nat.le_succ x).trans (prefix_ge_index (x+1))⟩

noncomputable def maxLength (x : ℕ) : ℕ := Nat.find (exists_cap x)

theorem maxLength_cap (x : ℕ) : x≤total (maxLength x+1) := Nat.find_spec (exists_cap x)

theorem maxLength_prefix {x : ℕ} (pos : 0 < maxLength x) : total (maxLength x)<x := by
  have fail := Nat.find_min (exists_cap x) (show maxLength x-1 < maxLength x by omega)
  have e : maxLength x-1+1=maxLength x := by omega
  change ¬x≤total (maxLength x-1+1) at fail
  rw [e] at fail
  omega

noncomputable def primeLengthSum (x : ℕ) : ℕ :=
  ∑ n ∈ range (maxLength x), (lengthPrimes x n).card

theorem block_le_primeLengthSum (x : ℕ) : (blocks x).card ≤ primeLengthSum x :=
  (moser_finite_sandwich (maxLength_cap x)).1

/-- The prime-counting surrogate has additive error o(x), in explicit integral
form: for every multiplier M the absolute error times M is eventually at most x. -/
theorem length_error_sublinear (M : ℕ) :
    ∀ᶠ x : ℕ in atTop, M*(primeLengthSum x-(blocks x).card) ≤ x := by
  obtain ⟨K,large⟩ := prefix_superquadratic M
  refine eventually_atTop.mpr ⟨M*(K*K),fun x hx => ?_⟩
  let j:=maxLength x
  have s := (moser_finite_sandwich (maxLength_cap x)).2
  change 2*primeLengthSum x ≤ 2*(blocks x).card+j*(j-1) at s
  have co : j*(j-1)≤j*j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have err : primeLengthSum x-(blocks x).card≤j*j := by omega
  have scaled := Nat.mul_le_mul_left M err
  by_cases zero : j=0
  · have hzero : M*(primeLengthSum x-(blocks x).card) ≤ 0 := by
      simpa only [zero,Nat.mul_zero] using scaled
    exact hzero.trans (Nat.zero_le x)
  by_cases enough : K≤j
  · exact scaled.trans ((large j enough).trans (maxLength_prefix (by omega : 0<j)).le)
  · exact scaled.trans ((Nat.mul_le_mul_left M (Nat.mul_le_mul (by omega : j≤K) (by omega : j≤K))).trans hx)

end Erdos358PrimeBlocks

#print axioms Erdos358PrimeBlocks.eventually_large_prime_index
#print axioms Erdos358PrimeBlocks.prefix_superquadratic
#print axioms Erdos358PrimeBlocks.length_error_sublinear
