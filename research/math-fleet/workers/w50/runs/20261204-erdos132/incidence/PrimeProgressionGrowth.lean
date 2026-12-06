import PrimeNumberTheoremAnd.Consequences

open Finset Filter Asymptotics
open scoped BigOperators

namespace Erdos132.PrimeProgressionGrowth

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
theorem eventually_linear (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, x ≤ C * theta q a x := by
  have equiv : theta q a ~[atTop] (fun x : ℝ => x / q.totient) :=
    chebyshev_asymptotic_pnt hq ha hlt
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
theorem threshold (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t n H R : ℕ, T ≤ t → t ≤ n → 0 < n → 0 < H →
      n ^ (primes q a t).card ≤ H ^ (2 * R) →
      (t : ℝ) ≤ C * ((2 * R : ℕ) * Real.log H) := by
  obtain ⟨C, hC, asymp⟩ := eventually_linear q a hq ha hlt
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.1 asymp
  obtain ⟨T, hT⟩ := exists_nat_ge x
  refine ⟨C,hC,T,?_⟩
  intro t n H R ht htn hn hh bound
  exact (hx (t : ℝ) (hT.trans (by exact_mod_cast ht))).trans
    (mul_le_mul_of_nonneg_left (of_product q a t n H R hn hh htn bound) hC.le)

end Erdos132.PrimeProgressionGrowth
#print axioms chebyshev_asymptotic_pnt
#print axioms Erdos132.PrimeProgressionGrowth.eventually_linear
#print axioms Erdos132.PrimeProgressionGrowth.of_product
#print axioms Erdos132.PrimeProgressionGrowth.threshold
