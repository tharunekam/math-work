import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- The actual length-N overlap for a positive shift is zero after the
interval runs out. Both values inside each summand are original sites. -/
noncomputable def originalWeylOverlap (f : ℕ → ℂ) (N h : ℕ) : ℂ :=
  ∑ j ∈ range (N-h), f (j+h)*starRingEnd ℂ (f j)

private theorem original_norm_add_cross (z w : ℂ) :
    ‖z+w‖^2=‖z‖^2+‖w‖^2+2*(w*starRingEnd ℂ z).re := by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- Exact triangular decomposition of an incomplete complex sum into
the diagonal and the positive genuine shifts, with their true interval
lengths. No endpoints are replaced by cyclic ones. -/
theorem actual_incomplete_weyl_overlap_identity (f : ℕ → ℂ) (N : ℕ) :
    ‖∑ j ∈ range N, f j‖^2 = (∑ j ∈ range N, ‖f j‖^2)+
      2*∑ i ∈ range N, (originalWeylOverlap f N (i+1)).re := by
  induction N with
  | zero => simp
  | succ N ih =>
    have last : originalWeylOverlap f (N+1) (N+1)=0 := by simp [originalWeylOverlap]
    have grow (i) (hi : i ∈ range N) :
        (originalWeylOverlap f (N+1) (i+1)).re=(originalWeylOverlap f N (i+1)).re+
          (f N*starRingEnd ℂ (f (N-(i+1)))).re := by
      have low := mem_range.mp hi
      have len : N+1-(i+1)=(N-(i+1))+1 := by omega
      have tip : N-(i+1)+(i+1)=N := by omega
      simp only [originalWeylOverlap,len,sum_range_succ,tip,Complex.add_re]
    have rev :
        (∑ i ∈ range N, (f N*starRingEnd ℂ (f (N-(i+1)))).re)=
        ∑ j ∈ range N, (f N*starRingEnd ℂ (f j)).re := by
      refine sum_bij (fun i _ => N-(i+1)) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_range] at hi ⊢
        omega
      · intro i hi j hj eq
        rw [mem_range] at hi hj
        omega
      · intro j hj
        rw [mem_range] at hj
        exact ⟨N-(j+1),mem_range.mpr (by omega),by omega⟩
      · intro i hi
        rfl
    have extra : (f N*starRingEnd ℂ (∑ j ∈ range N, f j)).re=
        ∑ j ∈ range N, (f N*starRingEnd ℂ (f j)).re := by
      rw [map_sum,mul_sum,Complex.re_sum]
    have expand : (∑ i ∈ range (N+1), (originalWeylOverlap f (N+1) (i+1)).re)=
        (∑ i ∈ range N, (originalWeylOverlap f N (i+1)).re)+
        (∑ j ∈ range N, (f N*starRingEnd ℂ (f j)).re) := by
      rw [sum_range_succ,last,Complex.zero_re,add_zero,sum_congr rfl grow,sum_add_distrib,rev]
    rw [expand,sum_range_succ,sum_range_succ,original_norm_add_cross,ih,extra]
    ring

end E138Regularity.Higher
