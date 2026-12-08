import Window

/-! The final sign selection uses the complete partition of the empirical
host. A bounded total mass of short cells suffices, irrespective of the sign
of the correlations on any selected good windows. -/

namespace E138Regularity

open Finset
open scoped BigOperators

/-- On a complete signed partition, large total absolute discrepancy and
small aggregate short mass force a long cell with positive relative gain. -/
theorem positive_long_partition_cell {ι : Type*} [Fintype ι]
    (m : ι→ℕ) (v : ι→ℝ) {H L γ : ℝ} (positive : 0<H) (gpos : 0<γ)
    (zero : ∑ i,v i=0) (total : ∑ i,(m i:ℝ)≤H)
    (cap : ∀ i,v i≤(m i:ℝ))
    (short : ∑ i,(if (m i:ℝ)<L then (m i:ℝ) else 0) ≤ γ*H)
    (absolute : 6*γ*H≤∑ i,|v i|) :
    ∃ i, L≤(m i:ℝ) ∧ γ*(m i:ℝ)≤v i := by
  classical
  by_contra no
  push Not at no
  have identity (i : ι) : |v i|=2*max (v i) 0-v i := by
    rcases le_total (v i) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h]
      ring
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
  have sumabs : (∑ i,|v i|)=2*∑ i,max (v i) 0 := by
    simp_rw [identity]
    rw [sum_sub_distrib,←mul_sum,zero,sub_zero]
  have each (i : ι) : max (v i) 0 ≤
      (if (m i:ℝ)<L then (m i:ℝ) else 0)+γ*(m i:ℝ) := by
    have g : 0≤γ*(m i:ℝ) := by positivity
    by_cases h : (m i:ℝ)<L
    · rw [if_pos h]
      exact (max_le (cap i) (Nat.cast_nonneg _)).trans (by linarith)
    · rw [if_neg h,zero_add]
      exact max_le (no i (le_of_not_gt h)).le g
  have upper := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_add_distrib,←mul_sum] at upper
  have sized := mul_le_mul_of_nonneg_left total gpos.le
  have strict := mul_pos gpos positive
  rw [sumabs] at absolute
  linarith only [absolute,upper,short,sized,strict]

private theorem partition_original_sum {ι : Type*} [Fintype ι] {M : ℕ}
    (b q m : ι→ℕ)
    (cover : (Σ i:ι, Fin (m i)) ≃ ↥(Icc 1 M))
    (site : ∀ i (j : Fin (m i)), (cover ⟨i,j⟩).val=b i+j.val*q i)
    (F : ℕ→ℝ) :
    (∑ i,∑ j∈range (m i),F (b i+j*q i))=∑ t∈Icc 1 M,F t := by
  classical
  calc
    _ = ∑ i,∑ j : Fin (m i),F ((cover ⟨i,j⟩).val) := by
      apply sum_congr rfl
      intro i _
      simp_rw [site]
      rw [Fin.sum_univ_eq_sum_range]
    _ = ∑ z : (Σ i:ι, Fin (m i)),F ((cover z).val) :=
      (Fintype.sum_sigma _).symm
    _ = ∑ z : ↥(Icc 1 M), F z.val := Equiv.sum_comp cover _
    _ = _ := Finset.sum_coe_sort (Icc 1 M) F

/-- The complete signed-partition argument in the exact original integer
interval and exact colour counts used by the registered inverse. -/
theorem red_progression_of_partition_mass {ι : Type*} [Fintype ι]
    {M : ℕ} (hm : 0<M) (χ : ℕ→Fin 2) (b q m : ι→ℕ) (step : ∀ i,0<q i)
    (cover : (Σ i:ι, Fin (m i)) ≃ ↥(Icc 1 M))
    (site : ∀ i (j : Fin (m i)), (cover ⟨i,j⟩).val=b i+j.val*q i)
    {L γ : ℝ} (gpos : 0<γ)
    (short : ∑ i,(if (m i:ℝ)<L then (m i:ℝ) else 0) ≤ γ*(M:ℝ))
    (absolute : 6*γ*(M:ℝ) ≤
      ∑ i,|(((range (m i)).filter fun j=>χ (b i+j*q i)=0).card:ℝ)
             -density χ M*(m i:ℝ)|) :
    ∃ b' q' n,0<q' ∧ (∀ j<n,1≤b'+j*q' ∧ b'+j*q'≤M) ∧
      L≤(n:ℝ) ∧ (density χ M+γ)*(n:ℝ)≤
        (((range n).filter fun j=>χ (b'+j*q')=0).card:ℝ) := by
  classical
  let c (i:ι) := (((range (m i)).filter fun j=>χ (b i+j*q i)=0).card:ℝ)
  let v (i:ι) := c i-density χ M*(m i:ℝ)
  have size : (∑ i,(m i:ℝ))=(M:ℝ) := by
    have e := partition_original_sum b q m cover site (fun _=>1)
    simpa [Nat.card_Icc] using e
  have reds : (∑ i,c i)=(((Icc 1 M).filter fun t=>χ t=0).card:ℝ) := by
    have e := partition_original_sum b q m cover site (fun t=>if χ t=0 then 1 else 0)
    simpa [c,Finset.sum_boole] using e
  have mr : (0:ℝ)<M := by exact_mod_cast hm
  have orig : (((Icc 1 M).filter fun t=>χ t=0).card:ℝ)=density χ M*(M:ℝ) := by
    unfold density
    field_simp
  have balance : ∑ i,v i=0 := by
    simp only [v,sum_sub_distrib,←mul_sum,reds,size,orig,sub_self]
  have cap (i:ι) : v i≤(m i:ℝ) := by
    have all : c i≤(m i:ℝ) := by
      dsimp [c]
      exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq (card_range (m i)))
    have nn := mul_nonneg (density_nonneg χ M) (Nat.cast_nonneg (m i): (0:ℝ)≤m i)
    dsimp [v]
    linarith
  obtain ⟨i,len,bias⟩ := positive_long_partition_cell m v mr gpos balance size.le
    cap short absolute
  refine ⟨b i,q i,m i,step i,?_,len,?_⟩
  · intro j hj
    have inside := (cover ⟨i,(⟨j,hj⟩:Fin (m i))⟩).property
    rw [site] at inside
    exact mem_Icc.mp inside
  · change γ*(m i:ℝ) ≤ c i-density χ M*(m i:ℝ) at bias
    change (density χ M+γ)*(m i:ℝ) ≤ c i
    rw [add_mul]
    linarith only [bias]

end E138Regularity
