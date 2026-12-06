import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Asymptotics
open scoped BigOperators

namespace Erdos132.ProgressionBudget

noncomputable def theta (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, if p % q = a then Real.log p else 0

def primes (q a t : ℕ) : Finset ℕ :=
  ((Finset.Iic t).filter Nat.Prime).filter fun p => p % q = a

theorem theta_nonneg (q a : ℕ) (x : ℝ) : 0 ≤ theta q a x := by
  apply Finset.sum_nonneg
  intro p hp
  have prime := (Finset.mem_filter.mp hp).2
  have h : (1 : ℝ) ≤ p := by exact_mod_cast prime.one_le
  split <;> first | exact Real.log_nonneg h | exact le_rfl

/-- A fixed primitive progression contributes at least a positive multiple
of x in logarithmic prime weights for all sufficiently large real x. -/
theorem eventually_linear (q a : ℕ) (hq : 1 ≤ q)
    (equiv : theta q a ~[atTop] (fun x : ℝ => x / q.totient)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, x ≤ C * theta q a x := by
  obtain ⟨B, hB, bound⟩ := equiv.isBigO_symm.exists_pos
  have phi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  refine ⟨B * q.totient, mul_pos hB phi, ?_⟩
  filter_upwards [bound.bound, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  change ‖x / (q.totient : ℝ)‖ ≤ B * ‖theta q a x‖ at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx0 phi.le),
    abs_of_nonneg (theta_nonneg q a x)] at hx
  calc
    x ≤ (B * theta q a x) * (q.totient : ℝ) := (div_le_iff₀ phi).mp hx
    _ = (B * q.totient) * theta q a x := by ring

theorem theta_nat (q a t : ℕ) :
    theta q a (t : ℝ) = ∑ p ∈ primes q a t, Real.log p := by
  simp [theta, primes, Finset.sum_filter]

/-- Apply the geometric product bound to every prime in the progression
up to t. This theorem tracks the actual height rather than a fixed exponent. -/
theorem of_product (q a t n H R : ℕ) (hn : 0 < n) (hh : 0 < H) (ht : t ≤ n)
    (bound : n ^ (primes q a t).card ≤ H ^ (2 * R)) :
    theta q a (t : ℝ) ≤ (2 * R : ℕ) * Real.log H := by
  rw [theta_nat]
  calc
    ∑ p ∈ primes q a t, Real.log p ≤ ∑ _p ∈ primes q a t, Real.log n := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp',_⟩ := Finset.mem_filter.mp hp
      obtain ⟨low,prime⟩ := Finset.mem_filter.mp hp'
      have hpn := (Finset.mem_Iic.mp low).trans ht
      apply Real.log_le_log
      · exact_mod_cast prime.pos
      · exact_mod_cast hpn
    _ = ((primes q a t).card : ℝ) * Real.log n := by simp
    _ ≤ (2 * R : ℕ) * Real.log H := by
      have casted : (n : ℝ) ^ (primes q a t).card ≤ (H : ℝ) ^ (2 * R) := by exact_mod_cast bound
      have positive : (0 : ℝ) < n := by exact_mod_cast hn
      simpa only [Real.log_pow] using Real.log_le_log (pow_pos positive _) casted

/-- Uniform obstruction for a fixed primitive residue class. The geometric
input is exactly the finite product inequality at the chosen cutoff t. -/
theorem threshold (q a : ℕ) (hq : 1 ≤ q)
    (equiv : theta q a ~[atTop] (fun x : ℝ => x / q.totient)) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t n H R : ℕ, T ≤ t → t ≤ n → 0 < n → 0 < H →
      n ^ (primes q a t).card ≤ H ^ (2 * R) →
      (t : ℝ) ≤ C * ((2 * R : ℕ) * Real.log H) := by
  obtain ⟨C, hC, asymp⟩ := eventually_linear q a hq equiv
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.1 asymp
  obtain ⟨T, hT⟩ := exists_nat_ge x
  refine ⟨C,hC,T,?_⟩
  intro t n H R ht htn hn hh bound
  exact (hx (t : ℝ) (hT.trans (by exact_mod_cast ht))).trans
    (mul_le_mul_of_nonneg_left (of_product q a t n H R hn hh htn bound) hC.le)

/-- With the geometric eligibility condition p² < n, the largest integer
cutoff is floor(sqrt(n-1)). For each fixed reduced progression a single
constant therefore bounds sqrt(n) by R log H for all sufficiently large n. -/
theorem square_root_rate (q a : ℕ) (hq : 1 ≤ q)
    (equiv : theta q a ~[atTop] (fun x : ℝ => x / q.totient)) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n H R : ℕ, N ≤ n → 0 < H →
      n ^ (primes q a (Nat.sqrt (n-1))).card ≤ H ^ (2 * R) →
      Real.sqrt n ≤ K * (R : ℝ) * Real.log H := by
  obtain ⟨C,hC,T,hT⟩ := threshold q a hq equiv
  refine ⟨4*C, by positivity, max 2 (T^2+1), ?_⟩
  intro n H R hn hH bound
  let t := Nat.sqrt (n-1)
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hcut : T ≤ t := Nat.le_sqrt'.mpr (by have := (le_max_right _ _).trans hn; omega)
  have ht : 1 ≤ t := Nat.le_sqrt'.mpr (by simp; omega)
  have htUpper : t ≤ n := (Nat.sqrt_le_self _).trans (Nat.sub_le ..)
  have weight := hT t n H R hcut htUpper (by omega) hH bound
  have sq : n ≤ (t+1)^2 := by
    have h := Nat.lt_succ_sqrt' (n-1)
    change n-1 < (t+1)^2 at h
    omega
  have hreal : Real.sqrt (n : ℝ) ≤ ((t+1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast sq⟩
  have tail : ((t+1 : ℕ) : ℝ) ≤ 2*(t : ℝ) := by exact_mod_cast (show t+1 ≤ 2*t by omega)
  calc
    Real.sqrt (n : ℝ) ≤ 2*(t : ℝ) := hreal.trans tail
    _ ≤ 2*(C*((2*R : ℕ)*Real.log H)) := by linarith only [weight]
    _ = (4*C)*(R : ℝ)*Real.log H := by push_cast; ring

/-- If the normalized logarithmic height grows little-o of sqrt(n), the
number of rare lengths in any family obeying the geometric obstruction tends
to infinity. Constants and the cardinality threshold depend only on q and a. -/
theorem divergence (q a : ℕ) (hq : 1 ≤ q)
    (equiv : theta q a ~[atTop] (fun x : ℝ => x / q.totient))
    (H R : ℕ → ℕ) (posH : ∀ᶠ n in atTop, 0 < H n)
    (geometry : ∀ᶠ n in atTop, n ^ (primes q a (Nat.sqrt (n-1))).card ≤ (H n)^(2*R n))
    (slow : (fun n : ℕ => Real.log (H n)) =o[atTop] (fun n : ℕ => Real.sqrt n)) :
    Tendsto R atTop atTop := by
  obtain ⟨K,hK,N,hN⟩ := square_root_rate q a hq equiv
  apply Filter.tendsto_atTop.2
  intro M
  let B : ℝ := K * ((M : ℝ)+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have eps : 0 < 1/(2*B) := by positivity
  filter_upwards [posH,geometry,slow.bound eps,eventually_ge_atTop (max N 1)] with n hp hg hs hn
  have hnN := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have growth := hN n (H n) (R n) hnN hp hg
  have nonneg : 0 ≤ Real.log (H n) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H n by omega))
  have sPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  change ‖Real.log (H n)‖ ≤ (1/(2*B))*‖Real.sqrt (n : ℝ)‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nonneg,abs_of_nonneg sPos.le] at hs
  have small : 2*B*Real.log (H n) ≤ Real.sqrt (n : ℝ) := by
    have resc := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*B by positivity)
    calc
      2*B*Real.log (H n) ≤ (2*B)*((1/(2*B))*Real.sqrt (n : ℝ)) := resc
      _ = Real.sqrt (n : ℝ) := by field_simp
  by_contra! few
  have hRM : (R n : ℝ) ≤ (M : ℝ)+1 := by exact_mod_cast (show R n ≤ M+1 by omega)
  have cmp : K*(R n : ℝ)*Real.log (H n) ≤ B*Real.log (H n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRM hK.le) nonneg
  linarith only [growth,cmp,small,sPos]

end Erdos132.ProgressionBudget
#print axioms Erdos132.ProgressionBudget.theta_nonneg
#print axioms Erdos132.ProgressionBudget.eventually_linear
#print axioms Erdos132.ProgressionBudget.theta_nat
#print axioms Erdos132.ProgressionBudget.of_product
#print axioms Erdos132.ProgressionBudget.threshold
#print axioms Erdos132.ProgressionBudget.square_root_rate
#print axioms Erdos132.ProgressionBudget.divergence
