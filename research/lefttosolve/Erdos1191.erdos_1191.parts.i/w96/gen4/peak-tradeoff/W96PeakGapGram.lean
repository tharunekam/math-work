import Mathlib

/-! # Exact window energy when all short positive differences occur once

The unweighted sliding-interval method is due to Plasma AI's L239. This finite
real-weight identity allows signed windows, including the first difference of
the parabolic window. No condition is placed on larger differences.
-/

namespace W96PeakGapGram

open Finset

/-- Signed convolution of finitely many window entries with the marks. -/
def window (B U : Finset ℤ) (v : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ i ∈ U, if t-i ∈ B then v i else 0

/-- Common support of two columns in the finite convolution matrix. -/
def overlap (B T : Finset ℤ) (i j : ℤ) : Finset ℤ :=
  T.filter (fun t => t-i ∈ B ∧ t-j ∈ B)

private theorem off_diagonal (B T : Finset ℤ) {N i j : ℤ}
    (lt : i<j) (small : j-i≤N)
    (inside : ∀ b ∈ B, b+j ∈ T)
    (short : ∀ d : ℤ, 0<d → d≤N → ∃! x : ℤ, x∈B ∧ x+d∈B) :
    (overlap B T i j).card=1 := by
  obtain ⟨b,hb,unique⟩ := short (j-i) (by omega) small
  have eq : overlap B T i j={b+j} := by
    ext t
    simp only [overlap,mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,left,right⟩
      have same := unique (t-j) ⟨right,by rwa [show t-j+(j-i)=t-i by omega]⟩
      omega
    · rintro rfl
      exact ⟨inside b hb.1, by simpa only [show b+j-i=b+(j-i) by omega] using hb.2, by simpa using hb.1⟩
  simp [eq]

/-- The diagonal column norm is the number of marks. Every off-diagonal
column product is one whenever all window offsets differ by at most N. -/
theorem overlap_card (B U T : Finset ℤ) (N : ℤ)
    (inside : ∀ b ∈ B, ∀ i ∈ U, b+i ∈ T)
    (width : ∀ i ∈ U, ∀ j ∈ U, j-i≤N)
    (short : ∀ d : ℤ, 0<d → d≤N → ∃! x : ℤ, x∈B ∧ x+d∈B)
    {i j : ℤ} (hi : i∈U) (hj : j∈U) :
    (overlap B T i j).card = if i=j then B.card else 1 := by
  by_cases eq : i=j
  · subst j
    have sets : overlap B T i i=B.image (fun b => b+i) := by
      ext t
      simp only [overlap,mem_filter,and_self,mem_image]
      constructor
      · rintro ⟨_,ht⟩
        exact ⟨t-i,ht,by omega⟩
      · rintro ⟨b,hb,rfl⟩
        exact ⟨inside b hb i hi,by simpa using hb⟩
    rw [if_pos rfl,sets]
    exact card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  · rw [if_neg eq]
    rcases lt_or_gt_of_ne eq with lt | gt
    · exact off_diagonal B T lt (width i hi j hj) (fun b hb => inside b hb j hj) short
    · have swap : overlap B T i j=overlap B T j i := by
        ext t
        simp only [overlap,mem_filter]
        tauto
      rw [swap]
      exact off_diagonal B T gt (width j hj i hi) (fun b hb => inside b hb i hi) short

/-- Exact Gram identity for all signed real test windows on a finite set of
offsets. The family of marks need only represent the positive gaps through N
uniquely. The ambient finite set T may be any superset of all translated
window locations. -/
theorem window_inner (B U T : Finset ℤ) (N : ℤ) (v w : ℤ → ℝ)
    (inside : ∀ b ∈ B, ∀ i ∈ U, b+i ∈ T)
    (width : ∀ i ∈ U, ∀ j ∈ U, j-i≤N)
    (short : ∀ d : ℤ, 0<d → d≤N → ∃! x : ℤ, x∈B ∧ x+d∈B) :
    (∑ t ∈ T, window B U v t * window B U w t) =
      (∑ i ∈ U, v i)*(∑ j ∈ U, w j)+((B.card:ℝ)-1)*(∑ i ∈ U, v i*w i) := by
  let term (t i j : ℤ) : ℝ := if t-i∈B ∧ t-j∈B then v i*w j else 0
  have expand (t : ℤ) : window B U v t*window B U w t=∑ i ∈ U, ∑ j ∈ U, term t i j := by
    unfold window
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hi : t-i∈B <;> by_cases hj : t-j∈B <;> simp [term,hi,hj]
  have pair (i j : ℤ) (hi : i∈U) (hj : j∈U) :
      (∑ t ∈ T, term t i j)=v i*w j + if j=i then ((B.card:ℝ)-1)*(v i*w i) else 0 := by
    have value : (∑ t ∈ T, term t i j)=((overlap B T i j).card:ℝ)*(v i*w j) := by
      simp only [term, ← Finset.sum_filter, overlap, sum_const, nsmul_eq_mul]
    rw [value,overlap_card B U T N inside width short hi hj]
    by_cases eq : i=j
    · subst j
      simp only [if_pos rfl]
      ring
    · simp [eq,Ne.symm eq]
  calc
    _ = ∑ t ∈ T, ∑ i ∈ U, ∑ j ∈ U, term t i j := sum_congr rfl (fun t _ => expand t)
    _ = ∑ i ∈ U, (v i*(∑ j ∈ U, w j)+((B.card:ℝ)-1)*(v i*w i)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      calc
        _ = ∑ j ∈ U, (v i*w j + if j=i then ((B.card:ℝ)-1)*(v i*w i) else 0) :=
          sum_congr rfl (fun j hj => pair i j hi hj)
        _ = _ := by simp [sum_add_distrib, ← mul_sum, hi]
    _ = _ := by rw [sum_add_distrib,← sum_mul,← mul_sum]

/-- The square-energy formula includes test windows with total sum zero. -/
theorem window_square (B U T : Finset ℤ) (N : ℤ) (v : ℤ → ℝ)
    (inside : ∀ b ∈ B, ∀ i ∈ U, b+i ∈ T)
    (width : ∀ i ∈ U, ∀ j ∈ U, j-i≤N)
    (short : ∀ d : ℤ, 0<d → d≤N → ∃! x : ℤ, x∈B ∧ x+d∈B) :
    (∑ t ∈ T, (window B U v t)^2) =
      (∑ i ∈ U, v i)^2+((B.card:ℝ)-1)*(∑ i ∈ U, (v i)^2) := by
  simpa only [pow_two] using window_inner B U T N v v inside width short

end W96PeakGapGram
