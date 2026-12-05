import Mathlib

/-! Finite reciprocal sums in the Mersenne-terminal argument for a cyclotomic
part of the binary seed of a unitary perfect number. -/
namespace MersenneSupplierWindow

open scoped BigOperators

/-- Subtracting a product of complements costs at most the sum of the individual gaps. -/
theorem complement_product (I : Finset ℕ) (f : ℕ → ℚ)
    (range : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1) :
    1 - (∏ i ∈ I, (1 - f i)) ≤ ∑ i ∈ I, f i := by
  suffices h : (∏ i ∈ I, (1 - f i)) ≤ 1 ∧
      1 - (∏ i ∈ I, (1 - f i)) ≤ ∑ i ∈ I, f i from h.2
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have h := range a (Finset.mem_insert_self a I)
    obtain ⟨hp, hs⟩ := ih (fun i hi => range i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · have hi := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h.2)
      linarith
    · nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hp)]

/-- When a chosen child has at least twice its parent's weight and children
are distinct, terminals carry at least half the total weight. -/
theorem terminal_sum (P T : Finset ℕ) (sub : T ⊆ P) (next : ℕ → ℕ) (v : ℕ → ℚ)
    (positive : ∀ p ∈ P, 0 ≤ v p)
    (inside : ∀ p ∈ P \ T, next p ∈ P)
    (inj : Set.InjOn next (↑(P \ T) : Set ℕ))
    (edge : ∀ p ∈ P \ T, v p + v p ≤ v (next p)) :
    (∑ p ∈ P, v p) ≤ 2 * ∑ p ∈ T, v p := by
  let U := P \ T
  have subset : U.image next ⊆ P := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact inside p hp
  have map : (∑ r ∈ U.image next, v r) = ∑ p ∈ U, v (next p) := Finset.sum_image inj
  have lift : (∑ r ∈ U.image next, v r) ≤ ∑ p ∈ P, v p :=
    Finset.sum_le_sum_of_subset_of_nonneg subset (fun p hp _ => positive p hp)
  have move := Finset.sum_le_sum edge
  change (∑ p ∈ U, (v p + v p)) ≤ ∑ p ∈ U, v (next p) at move
  rw [Finset.sum_add_distrib, ← map] at move
  have split : (∑ p ∈ U, v p) + ∑ p ∈ T, v p = ∑ p ∈ P, v p := Finset.sum_sdiff sub
  linarith

private theorem geometric_identity (n : ℕ) :
    (∑ k ∈ Finset.range n, (1/4 : ℚ)^k) + (4/3 : ℚ)*(1/4 : ℚ)^n = 4/3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Distinct terminal exponents differing by at least two give one geometric series. -/
theorem geometric_bound (T : Finset ℕ) (idx : ℕ → ℕ) (weight : ℕ → ℚ) (B : ℚ) (N : ℕ)
    (hB : 0 ≤ B) (inj : Set.InjOn idx (↑T : Set ℕ)) (bound : ∀ p ∈ T, idx p < N)
    (pointwise : ∀ p ∈ T, weight p ≤ B*(1/4 : ℚ)^(idx p)) :
    (∑ p ∈ T, weight p) ≤ B*(4/3) := by
  classical
  have within : T.image idx ⊆ Finset.range N := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (bound p hp)
  have remap : (∑ k ∈ T.image idx, (1/4 : ℚ)^k) = ∑ p ∈ T, (1/4 : ℚ)^(idx p) :=
    Finset.sum_image inj
  have major : (∑ k ∈ T.image idx, (1/4 : ℚ)^k) ≤ ∑ k ∈ Finset.range N, (1/4 : ℚ)^k :=
    Finset.sum_le_sum_of_subset_of_nonneg within (fun k _ _ => by positivity)
  have series_bound : (∑ k ∈ Finset.range N, (1/4 : ℚ)^k) ≤ 4/3 := by
    have h := geometric_identity N
    have pos : 0 ≤ (4/3 : ℚ)*(1/4 : ℚ)^N := by positivity
    linarith
  have total := Finset.sum_le_sum pointwise
  rw [← Finset.mul_sum, ← remap] at total
  exact total.trans (mul_le_mul_of_nonneg_left (major.trans series_bound) hB)

/-- With X=2^(2s), the rational terminal estimate forces exactly one exponent.
The upper premise is 189*(2^u-2)<512*(X+1), with terms moved to the right. -/
theorem exact_exponent {s u : ℕ} (four : 4 ≤ 2^(2*s))
    (lower : 2^(2*s) < 2^u) (estimate : 189*2^u < 512*2^(2*s)+890) :
    u = 2*s+1 := by
  have high : 2^u < 2^(2*s+2) := by
    rw [pow_add]
    norm_num
    omega
  have above : 2*s < u := by
    by_contra! h
    exact (not_le_of_gt lower) (Nat.pow_le_pow_right (by decide) h)
  have below : u < 2*s+2 := by
    by_contra! h
    exact (not_le_of_gt high) (Nat.pow_le_pow_right (by decide) h)
  omega

/-- The forced exponent cannot be prime when s exceeds one and is 1 modulo 3. -/
theorem residue_exclusion {s : ℕ} (hs : 1 < s) (hm : s % 3 = 1) :
    ¬ (2*s+1).Prime := by
  intro hp
  have hd : 3 ∣ 2*s+1 := by omega
  have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
  omega

end MersenneSupplierWindow
