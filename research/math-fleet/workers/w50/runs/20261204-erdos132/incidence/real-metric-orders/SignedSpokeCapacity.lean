import Mathlib

namespace Erdos132.SignedSpokeCapacity

open Finset
open scoped BigOperators

/-- At a fixed shift, every neighbor fiber has at most M sites. -/
theorem shifted_pairs {ι : Type*} [Fintype ι] (s : ι → ℕ) (shift : ι → ι)
    (M : ℕ) (bound : ∀ i, s i ≤ M) :
    (∑ i, s i * s (shift i)) ≤ (∑ i, s i) * M := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (s i) (bound (shift i))

/-- If every color in a signed bank occurs more than n times, it uses
strictly fewer colors than the largest site fiber. -/
theorem strict_bank {ι : Type*} [Fintype ι] (s : ι → ℕ) (shift : ι → ι)
    {M k n : ℕ} (hM : 0 < M) (bound : ∀ i, s i ≤ M) (total : ∑ i, s i = n)
    (copies : (n+1)*k ≤ ∑ i, s i*s (shift i)) : k < M := by
  have upper := shifted_pairs s shift M bound
  rw [total] at upper
  by_contra! le
  have lower := Nat.mul_le_mul_left (n+1) le
  nlinarith

/-- Any assignment of the M spokes to the strictly smaller bank must
identify two different pins. -/
theorem repeated_spoke {M k : ℕ} (lt : k < M) (label : Fin M → Fin k) :
    ∃ a b, a ≠ b ∧ label a = label b := by
  classical
  by_contra! h
  have inj : Function.Injective label := by
    intro a b eq
    by_contra neq
    exact h a b neq eq
  have cards := Fintype.card_le_of_injective label inj
  simp only [Fintype.card_fin] at cards
  omega

/-- In a real affine chart two different equal-value pins put the observer
on their perpendicular bisector in dot-product coordinates. -/
theorem equal_spokes {x y ax ay bx by' : ℝ}
    (h : (x-ax)^2 + (y-ay)^2 = (x-bx)^2+(y-by')^2) :
    2*((bx-ax)*x+(by'-ay)*y) = bx^2+by'^2-(ax^2+ay^2) := by
  linear_combination h

/-- The special case of two affine function samples per abscissa behind
the three-observer line lemma. -/
theorem two_by_two {x d e lo hi : ℝ} (hd : d ≠ 0) (he : e ≠ 0)
    (h₀ : x = lo ∨ x = hi) (h₁ : x+d = lo ∨ x+d = hi)
    (h₂ : x+e = lo ∨ x+e = hi) (h₃ : x+d+e = lo ∨ x+d+e = hi) :
    False := by
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;> grind

/-- Six pin pairs have insufficient capacity for six observers once an
ordinary observer line is forced by the parity of five neighbors. -/
theorem six_pair_count {ordinary triple : ℕ}
    (pairs : ordinary+3*triple=15) (cost : 2*ordinary+3*triple ≤ 15)
    (someOrdinary : 0 < ordinary) : False := by omega

/-- The bisector cover yields its sharp half-square capacity for L≥2. -/
theorem bisector_bound {n M L : ℕ} (hL : 2 ≤ L)
    (cover : 2*n ≤ 2*M+M*(M-1)*L) : 2*n ≤ M^2*L := by
  cases M with
  | zero => simpa using cover
  | succ m =>
    simp only [Nat.succ_sub_one] at cover
    have slack := Nat.mul_le_mul_left (m+1) hL
    nlinarith

/-- The small-maximum-fiber branch in the finite prime obstruction. -/
theorem small_fiber {n p M L : ℝ} (np : 0<n) (pp : 0<p)
    (mp : 0≤M) (lp : 0≤L) (large : 3*p≤n)
    (ceiling : M*p≤6*n+p) (cover : 2*n≤M^2*L) :
    p^2≤22*n*L := by
  have qm : 3*(M*p) ≤ 19*n := by linarith
  have mulbound := mul_self_le_mul_self (by positivity : 0≤3*(M*p)) qm
  have up := mul_le_mul_of_nonneg_right mulbound lp
  have low := mul_le_mul_of_nonneg_right cover (sq_nonneg p)
  have ns : n*(p^2) ≤ n*(22*n*L) := by
    nlinarith [sq_nonneg n, mul_nonneg (sq_nonneg n) lp]
  exact le_of_mul_le_mul_left ns np

/-- The circumcenter-triple count for large fibers, with the rounded
two-site term absorbed using n/p≥3. -/
theorem large_fiber {n p : ℝ} (pp : 0<p) (large : 3*p≤n)
    (count : (p-2)*p^2 ≤ 36*n^2) : p^3≤37*n^2 := by
  have np : 0 ≤ n := by linarith
  have sq := mul_self_le_mul_self (by positivity : 0≤3*p) large
  nlinarith [sq_nonneg p]

#print axioms shifted_pairs
#print axioms strict_bank
#print axioms repeated_spoke
#print axioms equal_spokes
#print axioms two_by_two
#print axioms six_pair_count
#print axioms bisector_bound
#print axioms small_fiber
#print axioms large_fiber

end Erdos132.SignedSpokeCapacity
