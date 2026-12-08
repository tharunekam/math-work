module

prelude
public import FormalConjectures.ErdosProblems.«41»
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.CountingPriceBridge
open Filter Set

/-- Turn any positive rational cubic rank threshold into a cofinal strict
integer bound for the original counting function. Index j is zero-based. -/
theorem counts (A : Set ℕ) (infinite : A.Infinite) (p q : ℕ) (pp : 0 < p)
    (high : ∀n : ℕ,∃j,n < j ∧ p*(j+1)^3 < q*Nat.nth (· ∈ A) j) (n : ℕ) :
    ∃N,n ≤ N ∧ p*(A ∩ Icc 1 N).ncard^3 < q*N := by
  classical
  let f := Nat.nth (· ∈ A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have whole : range f=A := Nat.range_nth_of_infinite infinite
  obtain ⟨j,late,bad⟩ := high (n+q+1)
  change p*(j+1)^3 < q*f j at bad
  have grows (i : ℕ) : i ≤ f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (inc (Nat.lt_succ_self i))
  let N := f j-1
  have fj := grows j
  have cover : A ∩ Icc 1 N ⊆ range (fun k : Fin j => f k.val) := by
    intro x hx
    have member : x ∈ range f := whole.symm ▸ hx.1
    obtain ⟨i,rfl⟩ := member
    have below : f i < f j := by have h := hx.2.2; unfold N at h; omega
    exact ⟨⟨i,inc.lt_iff_lt.mp below⟩,rfl⟩
  have cap := Set.ncard_le_ncard cover (Set.finite_range _)
  have fi : Function.Injective (fun k : Fin j => f k.val) := fun x y eq => Fin.ext (inc.injective eq)
  rw [Set.ncard_range_of_injective fi] at cap
  have smaller : (A ∩ Icc 1 N).ncard ≤ j := by simpa using cap
  have card := Nat.mul_le_mul_left p (Nat.pow_le_pow_left smaller 3)
  have gap : j^3+q ≤ (j+1)^3 := by
    have jq : q ≤ j := by omega
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
      Nat.add_mul, Nat.mul_add]
    omega
  have gain := Nat.mul_le_mul_left p gap
  rw [Nat.mul_add] at gain
  have pq : q ≤ p*q := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right q (by omega : 1 ≤ p))
  have last : f j=N+1 := by unfold N; omega
  rw [last,Nat.mul_add,Nat.mul_one] at bad
  exact ⟨N,by unfold N; omega,by omega⟩

private theorem ratio (k N p q : Nat) (np : 0 < N) (pp : 0 < p) (cap : p * k^3 ≤ q * N) :
    (k : ℝ) / (N : ℝ)^(1 / 3 : ℝ) ≤ ((q : ℝ) / p)^(1 / 3 : ℝ) := by
  have h : ((p * k^3 : Nat) : ℝ) ≤ ((q * N : Nat) : ℝ) := Nat.cast_le.mpr cap
  simp only [Nat.cast_mul, Nat.cast_pow] at h
  have pr : (0 : ℝ) < p := Nat.cast_pos.mpr pp
  have nr : (0 : ℝ) < N := Nat.cast_pos.mpr np
  have base : (k : ℝ)^3 ≤ (q : ℝ) / p * N := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ pr).2 (by simpa only [mul_comm ((k : ℝ)^3) (p : ℝ)] using h)
  have exp : (0 : ℝ) ≤ 1 / 3 := div_nonneg zero_le_one (Nat.cast_nonneg 3)
  have r := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k) 3) base exp
  have root : ((k : ℝ)^3)^(1 / 3 : ℝ) = k := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.pow_rpow_inv_natCast (n := 3) (x := (k : ℝ)) (Nat.cast_nonneg k) (by decide))
  rw [root, Real.mul_rpow (div_nonneg (Nat.cast_nonneg q) pr.le) nr.le] at r
  exact (div_le_iff₀ (Real.rpow_pos_of_pos nr _)).2 r

/-- Reusable exact-real adapter for the upstream liminf at any positive
denominator p; the cofinal data can come from a completely finite checker. -/
theorem real_bound (A : Set ℕ) (p q : ℕ) (pp : 0<p)
    (low : ∀n : ℕ,∃N,n≤N ∧ p*(A∩Icc 1 N).ncard^3<q*N) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))≤
      ((q:ℝ)/p)^(1/3:ℝ) := by
  refine Filter.liminf_le_of_frequently_le ?_ ?_
  · apply Filter.frequently_atTop.mpr
    intro n
    obtain ⟨N, le, strict⟩ := low (n + 1)
    exact ⟨N, Nat.le_of_lt le,
      ratio _ N p q (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) le) pp strict.le⟩
  · refine ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun N => ?_))⟩
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Erdos41.CountingPriceBridge
#print axioms Erdos41.CountingPriceBridge.counts
#print axioms Erdos41.CountingPriceBridge.real_bound
