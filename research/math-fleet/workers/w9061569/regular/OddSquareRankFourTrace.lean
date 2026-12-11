import Mathlib

namespace Erdos552
open scoped BigOperators

/-- Ordered distinct-pair count in a binary overlap row. -/
theorem odd_rank_four_overlap_diagonal {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (w : κ → ι → ℤ) (hb : ∀ b c, w b c = 0 ∨ w b c = 1) :
    (∑ b, (∑ c, w b c) * ((∑ c, w b c)-1)) =
      ∑ b, ∑ c, ∑ d ∈ Finset.univ.erase c, w b c * w b d := by
  classical
  apply Finset.sum_congr rfl
  intro b _
  let k : ℤ := ∑ c, w b c
  have hcut (c : ι) :
      (∑ d ∈ Finset.univ.erase c, w b c * w b d) =
        w b c * (k - w b c) := by
    rw [← Finset.mul_sum]
    have h := Finset.sum_erase_add Finset.univ (w b) (Finset.mem_univ c)
    change (∑ d ∈ Finset.univ.erase c, w b d) + w b c = k at h
    congr 1
    omega
  change k * (k - 1) = _
  calc
    k*(k-1) = ∑ c, w b c * (k-1) := by rw [← Finset.sum_mul]; rfl
    _ = ∑ c, w b c * (k-w b c) := by
      apply Finset.sum_congr rfl
      intro c _
      rcases hb b c with h | h <;> simp [h]
    _ = ∑ c, ∑ d ∈ Finset.univ.erase c, w b c * w b d := by
      simp_rw [hcut]

/-- Count repeated overlaps using only the supported columns. -/
theorem odd_rank_four_repeated_overlap_total {ι κ ν : Type*}
    [Fintype κ] (I : Finset ι) (Z : Finset ν)
    (S : ι → ν → ℕ) (R : κ → ν → ℕ) (k : ι → κ → ℕ)
    (hs : ∀ c ∈ Z, (∑ i ∈ I, S i c) ≤ 2)
    (hr : ∀ c ∈ Z, (∑ b, R b c) = 2)
    (hk : ∀ i ∈ I, ∀ b,
      (if 2 ≤ k i b then k i b else 0) ≤ ∑ c ∈ Z, S i c * R b c) :
    (∑ i ∈ I, ∑ b, (if 2 ≤ k i b then k i b else 0)) ≤ 4 * Z.card := by
  classical
  calc
    (∑ i ∈ I, ∑ b, (if 2 ≤ k i b then k i b else 0)) ≤
        ∑ i ∈ I, ∑ b, ∑ c ∈ Z, S i c * R b c := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum (fun b _ => hk i hi b)
    _ = ∑ i ∈ I, ∑ c ∈ Z, ∑ b, S i c * R b c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ c ∈ Z, ∑ i ∈ I, ∑ b, S i c * R b c := by
      rw [Finset.sum_comm]
    _ = ∑ c ∈ Z, (∑ i ∈ I, S i c) * (∑ b, R b c) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ ∑ _c ∈ Z, 4 := by
      apply Finset.sum_le_sum
      intro c hc
      rw [hr c hc]
      have h := hs c hc
      omega
    _ = 4 * Z.card := by simp [Nat.mul_comm]

/-- A bounded repeated overlap contributes at most 23 times its size. -/
theorem odd_rank_four_overlap_weight (k : ℤ)
    (h0 : 0 ≤ k) (h24 : 2 ≤ k → k ≤ 24) :
    k*(k-1) ≤ 23*(if 2 ≤ k then k else 0) := by
  split_ifs with h
  · have hp := mul_nonneg h0 (show 0 ≤ 24-k by linarith [h24 h])
    nlinarith
  · have he : k=0 ∨ k=1 := by omega
    rcases he with he | he <;> simp [he]

/-- Sum of the middle-block diagonal defect over nonheavy labels. -/
theorem odd_rank_four_middle_defect_budget (D z q g : ℕ)
    (hz : z ≤ 4*D) (hq : q ≤ 4*z) (hg : g ≤ 23*q) :
    g ≤ 368*D := by omega

/-- Two-block norm estimate, exact squared Cauchy-Schwarz. -/
theorem odd_rank_four_block_norm (a b c u v : ℝ) :
    (a*u+b*v)^2+(b*u+c*v)^2 ≤
      (a^2+2*b^2+c^2)*(u^2+v^2) := by
  nlinarith [sq_nonneg (a*v-b*u), sq_nonneg (b*v-c*u)]

theorem odd_rank_four_block_budget (D A R Q : ℝ)
    (hD : 1 ≤ D) (hA : A ≤ 5*D) (hR : R ≤ 2*D)
    (hQ : Q ≤ 370*D+2) :
    A+2*R+Q ≤ 400*D := by linarith

/-- Each exceptional eigenvector contributes at least -20 sqrt(D)
to the trace outside the heavy coordinate subspace. -/
theorem odd_rank_four_projected_trace (r lam t : ℝ)
    (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : |lam|*t ≤ 20*r) :
    -20*r ≤ lam*t^2 := by
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (neg_abs_le lam) ht0) ht0
  have hm := mul_le_mul_of_nonneg_right h ht0
  have hn := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 20*r by positivity)
  nlinarith

theorem odd_rank_four_constant_mass (D : ℝ) (hD : 6 ≤ D) :
    6*(D+1) < D^2+D+1 := by
  nlinarith [mul_nonneg (show 0 ≤ D-6 by linarith) (show 0 ≤ D+1 by linarith)]

/-- Final scalar contradiction at the explicit nonsquare-order threshold.
The vanishing trace on the rational nonexceptional subspace is a
separate spectral argument in the mathematical proof. -/
theorem odd_rank_four_trace_exclusion (D r e t : ℝ)
    (hD : 7396 ≤ D) (hr : 0 ≤ r) (hs : r^2 = D)
    (he : e < 1) (ht : t ≤ 0)
    (htrace : D+1-86*r-e ≤ t) : False := by
  have hr' : 86 ≤ r := by
    by_contra! hh
    have hp := mul_pos (sub_pos.mpr hh) (show 0 < 86+r by linarith)
    nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hr') hr
  have hDr : 86*r ≤ D := by nlinarith
  linarith

end Erdos552

#print axioms Erdos552.odd_rank_four_overlap_diagonal
#print axioms Erdos552.odd_rank_four_repeated_overlap_total
#print axioms Erdos552.odd_rank_four_overlap_weight
#print axioms Erdos552.odd_rank_four_middle_defect_budget
#print axioms Erdos552.odd_rank_four_block_norm
#print axioms Erdos552.odd_rank_four_block_budget
#print axioms Erdos552.odd_rank_four_projected_trace
#print axioms Erdos552.odd_rank_four_constant_mass
#print axioms Erdos552.odd_rank_four_trace_exclusion
