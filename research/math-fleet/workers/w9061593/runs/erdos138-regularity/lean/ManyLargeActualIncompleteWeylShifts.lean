import ActualIncompleteWeylOverlap

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

theorem actual_incomplete_weyl_overlap_cap (f : ℕ → ℂ) (N h : ℕ)
    (unit : ∀ x, ‖f x‖≤1) : ‖originalWeylOverlap f N h‖≤((N-h:ℕ):ℝ) := by
  unfold originalWeylOverlap
  calc
    _ ≤ ∑ j ∈ range (N-h), ‖f (j+h)*starRingEnd ℂ (f j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (N-h), (1:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_conj]
      simpa only [one_mul] using mul_le_mul (unit (j+h)) (unit j) (norm_nonneg _) zero_le_one
    _ = _ := by simp

/-- A large incomplete sum has a positive density of genuinely
large proper shifts. Each selected derivative lives on its full
actual overlap of length N-h. -/
theorem many_large_actual_incomplete_weyl_shifts (f : ℕ → ℂ) (N : ℕ) (δ : ℝ)
    (unit : ∀ x, ‖f x‖≤1) (dp : 0<δ) (size : 8≤δ^2*(N:ℝ))
    (signal : δ*(N:ℝ)≤‖∑ j ∈ range N, f j‖) :
    ∃ S : Finset ℕ, δ^2*(N:ℝ)/4≤S.card ∧ ∀ h ∈ S,
      0<h ∧ h<N ∧ δ^2*(N:ℝ)/8≤‖originalWeylOverlap f N h‖ ∧
        δ^2*(N:ℝ)/8≤((N-h:ℕ):ℝ) := by
  classical
  have np : 0<N := by
    by_contra! zero
    have n0 : N=0 := by omega
    norm_num [n0] at size
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  let θ := δ^2*(N:ℝ)/8
  have th : 0<θ := by dsimp only [θ]; positivity
  let H := (range N).filter (fun i => θ≤‖originalWeylOverlap f N (i+1)‖)
  have subset : H ⊆ range N := filter_subset _ _
  have selected : (range N).filter (fun i => i ∈ H)=H := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨subset h,h⟩⟩
  have diag : (∑ i ∈ range N, ‖f i‖^2)≤N := calc
    _ ≤ ∑ _i ∈ range N, (1:ℝ) := sum_le_sum (fun i _ => by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (unit i) 2)
    _ = _ := by simp
  have point (i) (hi : i ∈ range N) :
      (originalWeylOverlap f N (i+1)).re≤θ+(if i ∈ H then (N:ℝ) else 0) := by
    have re := Complex.re_le_norm (originalWeylOverlap f N (i+1))
    by_cases inside : i ∈ H
    · rw [if_pos inside]
      have top := actual_incomplete_weyl_overlap_cap f N (i+1) unit
      have len : ((N-(i+1):ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N (i+1)
      linarith only [re,top,len,th]
    · rw [if_neg inside,add_zero]
      by_contra! bad
      exact inside (mem_filter.mpr ⟨hi,bad.le.trans re⟩)
  have budget : (∑ i ∈ range N, (originalWeylOverlap f N (i+1)).re)≤
      (N:ℝ)*θ+(H.card:ℝ)*N := calc
    _ ≤ ∑ i ∈ range N, (θ+(if i ∈ H then (N:ℝ) else 0)) := sum_le_sum point
    _ = _ := by
      rw [sum_add_distrib,←sum_filter,selected]
      simp only [sum_const,card_range,nsmul_eq_mul]
  have energy := pow_le_pow_left₀ (mul_nonneg dp.le nr.le) signal 2
  rw [actual_incomplete_weyl_overlap_identity] at energy
  have weight : θ*2≤H.card := by
    by_contra! low
    have small := mul_lt_mul_of_pos_right low nr
    have slack := mul_le_mul_of_nonneg_right size nr.le
    dsimp only [θ] at budget small
    nlinarith only [energy,diag,budget,small,slack]
  let S := H.image (fun i => i+1)
  have count : S.card=H.card := card_image_of_injective _ (fun _ _ eq => Nat.add_right_cancel eq)
  refine ⟨S,?_,?_⟩
  · rw [count]
    dsimp only [θ] at weight
    linarith only [weight]
  · intro h hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    obtain ⟨below,large⟩ := mem_filter.mp hi
    have cap := large.trans (actual_incomplete_weyl_overlap_cap f N (i+1) unit)
    have room : i+1<N := by
      by_contra! no
      have zero : N-(i+1)=0 := by omega
      rw [zero,Nat.cast_zero] at cap
      exact (not_le_of_gt th) cap
    exact ⟨Nat.succ_pos _,room,large,cap⟩

end E138Regularity.Higher
