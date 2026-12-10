import Mathlib

namespace Erdos552

open scoped BigOperators

theorem odd_completion_negative_neighbor {ι : Type*} [Fintype ι]
    (b e : ι → ℤ) (v : ι)
    (hb : ∀ i, 0 ≤ b i) (hv : 0 < e v) (hbv : 0 < b v)
    (hz : (∑ i, b i * e i) = 0) :
    ∃ i, 0 < b i ∧ e i < 0 := by
  classical
  by_contra! h
  have hp : ∀ i, 0 ≤ b i * e i := by
    intro i
    by_cases hi : b i = 0
    · simp [hi]
    · exact mul_nonneg (hb i) (h i (by have := hb i; omega))
  have hs := Finset.single_le_sum (f := fun i => b i * e i)
    (fun i _ => hp i) (Finset.mem_univ v)
  have hvp := mul_pos hbv hv
  linarith

theorem odd_completion_cover_packing {ι κ : Type*} [Fintype κ]
    (X : κ → ι → ℤ) (v : ι) (S : Finset ι)
    (hcover : ∀ h, X h v ≤ X h v * (∑ i ∈ S, X h i))
    (hpair : ∀ i ∈ S, (∑ h, X h v * X h i) ≤ 1) :
    (∑ h, X h v) ≤ (S.card : ℤ) := by
  classical
  calc
    (∑ h, X h v) ≤ ∑ h, X h v * (∑ i ∈ S, X h i) :=
      Finset.sum_le_sum (fun h _ => hcover h)
    _ = ∑ i ∈ S, ∑ h, X h v * X h i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ S, (1 : ℤ) := Finset.sum_le_sum (fun i hi => hpair i hi)
    _ = (S.card : ℤ) := by simp

theorem odd_completion_binary_entry {ι : Type*} [Fintype ι]
    (q : ι → ℤ) (hs : (∑ i, q i) = 2)
    (hsq : (∑ i, q i^2) = 2) (v : ι) :
    q v = 0 ∨ q v = 1 := by
  classical
  have hp : ∀ i, 0 ≤ q i^2-q i := by
    intro i
    by_cases h : q i ≤ 0
    · have := mul_nonneg (show 0 ≤ -q i by omega) (show 0 ≤ 1-q i by omega)
      nlinarith
    · have := mul_nonneg (show 0 ≤ q i by omega) (show 0 ≤ q i-1 by omega)
      nlinarith
  have hz : (∑ i, (q i^2-q i)) = 0 := by
    rw [Finset.sum_sub_distrib, hsq, hs]
    norm_num
  have hv := Finset.single_le_sum (f := fun i => q i^2-q i)
    (fun i _ => hp i) (Finset.mem_univ v)
  have he : q v * (q v-1) = 0 := by
    nlinarith only [hp v, hv, hz]
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem odd_completion_diag_zero (u q : ℤ)
    (hu : u % 2 = 1) (hq : q = 1-u)
    (hb : q = 0 ∨ q = 1) : q = 0 := by omega

theorem odd_completion_square_trace (w k : ℤ) (hw : 2 ≤ w)
    (h : w^2+1 = k*w) : False := by
  have he : w*(k-w) = 1 := by nlinarith only [h]
  have hp : 0 < k-w := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w by omega) hn
    linarith
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ k-w by omega) (show 0 ≤ w by omega)
  linarith

theorem odd_completion_label_bound (a s r z n₁ n₂ p : ℤ)
    (hs : s = 2*a+1+r) (hn₁ : a ≤ n₁) (hn₂ : a ≤ n₂)
    (hcover : n₁+n₂-p ≤ s-z) (hsmall : p ≤ r) :
    z ≤ 2*r+1 := by omega

theorem odd_completion_support_gap (a s r p z₁ z₂ : ℤ)
    (hs : s = 2*a+1+r) (hp : a ≤ p) (hc : p ≤ z₁+z₂-2)
    (h₁ : z₁ ≤ 2*r+1) (h₂ : z₂ ≤ 2*r+1) :
    a ≤ 4*r ∧ 9*a+4 ≤ 4*s := by omega

end Erdos552

#print axioms Erdos552.odd_completion_negative_neighbor
#print axioms Erdos552.odd_completion_cover_packing
#print axioms Erdos552.odd_completion_binary_entry
#print axioms Erdos552.odd_completion_diag_zero
#print axioms Erdos552.odd_completion_square_trace
#print axioms Erdos552.odd_completion_label_bound
#print axioms Erdos552.odd_completion_support_gap
