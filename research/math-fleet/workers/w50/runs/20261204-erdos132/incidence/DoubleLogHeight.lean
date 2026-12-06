import VariableQuadraticHeight
import Mathlib.Data.Nat.Sqrt

namespace Erdos132.DoubleLogHeight

open Finset
open Erdos132.DiameterArc (Plane)
open OMA.S_erdos_132 (rareDistances)
open scoped BigOperators

/-- Number of distinct inert primes guaranteed by the elementary product bound
at size n. Both logarithms are integer floors. -/
def capacity (c n : ℕ) : ℕ := Nat.log 3 (Nat.log (4*c) (n-1))

theorem threshold (c k n : ℕ) (hc : 0 < c) (large : (4*c)^(3^k) < n) :
    k ≤ capacity c n := by
  have hp : 0 < (4*c)^(3^k) := pow_pos (by omega) _
  have lower : 3^k ≤ Nat.log (4*c) (n-1) :=
    (Nat.le_log_iff_pow_le (by omega : 1 < 4*c) (by omega : n-1 ≠ 0)).2 (by omega)
  have positive : 0 < 3^k := pow_pos (by decide) _
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : Nat.log (4*c) (n-1) ≠ 0)).2 lower

/-- Even when D varies, the capacity is bounded by D times the number of rare
distances. Only the normalized rare squared norms have a height bound. -/
theorem integral (c D : ℕ) (hc : 0 < c) (A : Finset Plane) (two : 2 ≤ A.card)
    (site : Plane → QuadraticLatticeHeight.Site) (label : ℝ → ℤ)
    (metric : ∀ x ∈ A, ∀ y ∈ A, label (dist x y) = QuadraticLatticeHeight.normSq c (site x) (site y))
    (height : ∀ d ∈ rareDistances A, 0 < label d ∧ label d ≤ (A.card^D : ℕ)) :
    capacity c A.card ≤ D*(rareDistances A).card := by
  let L := Nat.log (4*c) (A.card-1)
  let k := Nat.log 3 L
  change k ≤ D*(rareDistances A).card
  by_cases empty : L = 0
  · simp [k, empty, Nat.log_zero_right]
  have reduced : 3^k ≤ L := Nat.pow_log_le_self 3 empty
  have numeric := QuadraticPrimeBudget.twice_exponent k
  have upper : (4*c)^L ≤ A.card-1 := Nat.pow_log_le_self (4*c) (by omega)
  have exp_bound : 2*QuadraticPrimeBudget.exponent k ≤ L := by omega
  have nested := (Nat.pow_le_pow_right (by omega : 0 < 4*c) exp_bound).trans upper
  obtain ⟨P, size, product, eligible⟩ := QuadraticPrimeBudget.effective_squared_list c k hc
  have small : (∏ p ∈ P, p^2) < A.card := by omega
  simpa only [size] using QuadraticLatticeHeight.height_count c A site label metric D height
    P eligible two small

/-- Bound on an arbitrary Euclidean configuration from its integer squared
distance table and one normalized triangle-area square class. -/
theorem intrinsic (c D : ℕ) (hc : 0 < c) (A : Finset Plane)
    (two : 2 ≤ A.card) (coeff : 4*c ≤ A.card) (model : IntrinsicPolynomialHeight.Model A c D) :
    capacity c A.card ≤ (2*D+1)*(rareDistances A).card := by
  obtain ⟨f, t, label, metric, height⟩ := IntrinsicPolynomialHeight.rational_model A c D hc model
  obtain ⟨site, tag, integralMetric, bound⟩ := RationalQuadraticHeight.integral_model A c D hc
    two coeff f t label metric height
  exact integral c (2*D+1) hc A two site tag integralMetric bound

theorem square_root (c D : ℕ) (hc : 0 < c) (A : Finset Plane) (two : 2 ≤ A.card)
    (coeff : 4*c ≤ A.card) (model : IntrinsicPolynomialHeight.Model A c D)
    (slow : 2*D+1 ≤ Nat.sqrt (capacity c A.card)) :
    Nat.sqrt (capacity c A.card) ≤ (rareDistances A).card := by
  let k := Nat.sqrt (capacity c A.card)
  have h : k*k ≤ capacity c A.card := Nat.sqrt_le _
  have scale : 2*D+1 ≤ k := slow
  have bound := (intrinsic c D hc A two coeff model).trans
    (Nat.mul_le_mul_right (rareDistances A).card scale)
  change k ≤ (rareDistances A).card
  by_contra! few
  have strict := Nat.mul_lt_mul_of_pos_left few (by omega : 0 < k)
  exact (not_lt_of_ge (h.trans bound)) strict

/-- Uniform divergence permits a growing exponent D of order sqrt(log log n),
so the permitted normalized rare squared lengths can exceed every fixed power
of the number of sites. The fixed parameter c is intrinsic to one anchor triangle. -/
theorem eventually_many (c m : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ A : Finset Plane, N ≤ A.card → ∀ D : ℕ,
      IntrinsicPolynomialHeight.Model A c D → 2*D+1 ≤ Nat.sqrt (capacity c A.card) →
      m ≤ (rareDistances A).card := by
  refine ⟨max (4*c) ((4*c)^(3^(m^2))+1), ?_⟩
  intro A large D model slow
  have coeff := (le_max_left _ _).trans large
  have big := (le_max_right _ _).trans large
  have enough := threshold c (m^2) A.card hc (by omega)
  exact (Nat.le_sqrt'.mpr enough).trans (square_root c D hc A (by omega) coeff model slow)

end Erdos132.DoubleLogHeight

#print axioms Erdos132.DoubleLogHeight.threshold
#print axioms Erdos132.DoubleLogHeight.integral
#print axioms Erdos132.DoubleLogHeight.intrinsic
#print axioms Erdos132.DoubleLogHeight.square_root
#print axioms Erdos132.DoubleLogHeight.eventually_many
