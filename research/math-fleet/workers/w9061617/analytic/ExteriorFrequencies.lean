import StationaryFrequencyBands

namespace Fleet687.ClassicalPairs
open Finset

/-- A whole block of exterior modes is controlled by its integer distances
from the nearer edge. This applies on the left, right and negative-frequency
sides of the stationary band. -/
theorem exterior_frequencies (s : Finset ℕ) (J : ℕ → ℂ) (d : ℕ → ℕ) {K : ℕ} {C : ℝ}
    (cp : 0 ≤ C) (inside : ∀ j ∈ s, d j ∈ Ico 1 K)
    (inj : ∀ j ∈ s, ∀ k ∈ s, d j=d k → j=k)
    (mode : ∀ j ∈ s, ‖J j‖ ≤ C/d j) :
    ‖∑ j ∈ s, J j‖ ≤ 4*C*(K:ℝ)^((1:ℝ)/4) := by
  classical
  have sub : s.image d ⊆ Ico 1 K := by
    intro h hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact inside j hj
  have sum : ∑ j ∈ s, 1/(d j:ℝ) ≤ ∑ h ∈ Ico 1 K, 1/(h:ℝ) := by
    rw [←sum_image (by intro j hj k hk h; exact inj j hj k hk h)]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)
  calc
    _ ≤ ∑ j ∈ s, C/d j := (norm_sum_le _ _).trans (sum_le_sum mode)
    _ = C*(∑ j ∈ s, 1/(d j:ℝ)) := by simp only [mul_sum,div_eq_mul_inv,one_mul]
    _ ≤ C*(4*(K:ℝ)^((1:ℝ)/4)) := mul_le_mul_of_nonneg_left (sum.trans (exterior_mode_sum K)) cp
    _ = _ := by ring

/-- Two boundary strips can both be discarded at their uniform
second-derivative cost, even if the strips overlap. -/
theorem stationary_edge_frequencies (s : Finset ℕ) (J : ℕ → ℂ) {u v w L E : ℝ}
    (lp : 0 < L) (wp : 0 ≤ w) (up : 0 ≤ u+w) (vp : 0 ≤ v+w) (ep : 0 ≤ E)
    (edges : ∀ k ∈ s, |L*k-u| ≤ w ∨ |L*k-v| ≤ w)
    (mode : ∀ k ∈ s, ‖J k‖ ≤ E) :
    ‖∑ k ∈ s, J k‖ ≤ (4*w/L+2)*E := by
  classical
  let A := s.filter (fun k ↦ u-w ≤ L*k ∧ L*k ≤ u+w)
  let B := s.filter (fun k ↦ v-w ≤ L*k ∧ L*k ≤ v+w)
  have left : (A.card:ℝ) ≤ ((u+w)-(u-w))/L+1 :=
    filtered_frequency_count s lp (by linarith) up
  have right : (B.card:ℝ) ≤ ((v+w)-(v-w))/L+1 :=
    filtered_frequency_count s lp (by linarith) vp
  have cover : s ⊆ A ∪ B := by
    intro k hk
    apply mem_union.mpr
    rcases edges k hk with e | e
    · left
      apply mem_filter.mpr
      have d := abs_le.mp e
      exact ⟨hk,by linarith [d.1],by linarith [d.2]⟩
    · right
      apply mem_filter.mpr
      have d := abs_le.mp e
      exact ⟨hk,by linarith [d.1],by linarith [d.2]⟩
  have size : (s.card:ℝ) ≤ A.card+B.card := by exact_mod_cast (card_le_card cover).trans (card_union_le _ _)
  have count : (s.card:ℝ) ≤ 4*w/L+2 := by linarith [left,right]
  calc
    _ ≤ ∑ _k ∈ s, E := (norm_sum_le _ _).trans (sum_le_sum mode)
    _ = (s.card:ℝ)*E := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right count ep

#print axioms exterior_frequencies
#print axioms stationary_edge_frequencies
end Fleet687.ClassicalPairs
