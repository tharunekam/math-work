import OneSidedBlocks

namespace WilsonOneSided
open Finset

/-- One rational approximation fiber either already has a forward subset
sum within ε of an integer, or all its reciprocal weights sum to at most
q(1+2ε). The estimate is uniform in the common numerator b. -/
theorem weight_in_rational_fiber {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x w : ι → ℝ) {q : ℕ} (b : ℤ) {eps : ℝ} (qpos : 0 < q) (epos : 0 < eps) (small : eps < 1)
    (error : ∀ i ∈ S, 0 < |x i - (b:ℝ)/q| ∧ |x i - (b:ℝ)/q| ≤ eps/(q:ℝ))
    (weight : ∀ i ∈ S, w i ≤ (q:ℝ) * |x i - (b:ℝ)/q|)
    (avoids : ∀ T ⊆ S, T.Nonempty → ∀ z : ℤ,
      ¬(0 < (∑ i ∈ T,x i) - z ∧ (∑ i ∈ T,x i) - z ≤ eps)) :
    (∑ i ∈ S,w i) ≤ (q:ℝ)*(1+2*eps) := by
  classical
  let base : ℝ := (b:ℝ)/q
  let P := S.filter (fun i => base < x i)
  let N := S\P
  have inS : P ⊆ S := Finset.filter_subset _ _
  have inN : N ⊆ S := by
    intro i hi
    exact (mem_sdiff.mp hi).1
  have qR : 0 < (q:ℝ) := by exact_mod_cast qpos
  have rational : (q:ℝ)*base=(b:ℝ) := by
    dsimp [base]
    field_simp
  have positive (i : ι) (hi : i ∈ P) : 0 < x i - base ∧ x i - base ≤ eps/(q:ℝ) := by
    obtain ⟨hs,lt⟩ := mem_filter.mp hi
    have pos := sub_pos.mpr lt
    exact ⟨pos,by simpa only [base,abs_of_pos pos] using (error i hs).2⟩
  have negative (i : ι) (hi : i ∈ N) : 0 < base - x i ∧ base - x i ≤ eps/(q:ℝ) := by
    obtain ⟨hs,out⟩ := mem_sdiff.mp hi
    have upper : x i ≤ base := le_of_not_gt (fun h => out (mem_filter.mpr ⟨hs,h⟩))
    have ne : x i - base ≠ 0 := (abs_pos.mp (error i hs).1)
    have neg : x i - base < 0 := by
      by_contra! lower
      exact ne (le_antisymm (sub_nonpos.mpr upper) lower)
    have bound := (error i hs).2
    change |x i - base| ≤ eps/(q:ℝ) at bound
    rw [abs_of_neg neg] at bound
    exact ⟨by linarith,by linarith⟩
  have Plimit : P.card < q := by
    by_contra! many
    obtain ⟨T,sub,size,pos,amount⟩ :=
      positive_block P (fun i => x i-base) qpos epos many positive
    have sumEq : (∑ i ∈ T,(x i-base)) = (∑ i ∈ T,x i) - (b:ℝ) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul,size]
      rw [rational]
    rw [sumEq] at pos amount
    apply avoids T (by intro i hi; exact inS (sub hi)) (Finset.card_pos.mp (by omega)) b
    exact ⟨pos,amount⟩
  have Psum : (∑ i ∈ P,(x i-base)) ≤ eps := by
    calc
      _ ≤ ∑ _i ∈ P,eps/(q:ℝ) := Finset.sum_le_sum (fun i hi => (positive i hi).2)
      _ = (P.card:ℝ)*(eps/(q:ℝ)) := by simp
      _ ≤ (q:ℝ)*(eps/(q:ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Plimit.le) (by positivity)
      _ = eps := by field_simp
  have Nsum : (∑ i ∈ N,(base-x i)) ≤ 1+eps := by
    by_contra! heavy
    obtain ⟨T,sub,div,pos,amount,some⟩ :=
      negative_block N (fun i => base-x i) qpos epos small negative heavy
    obtain ⟨t,size⟩ := div
    have sumEq : (∑ i ∈ T,(base-x i)) = ((t:ℝ)*b) - (∑ i ∈ T,x i) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul,size,Nat.cast_mul]
      linear_combination (t:ℝ)*rational
    rw [sumEq] at pos amount
    apply avoids T (by intro i hi; exact inN (sub hi)) some ((t:ℤ)*b-1)
    push_cast
    constructor <;> linarith
  have normP : (∑ i ∈ P,|x i-base|) = ∑ i ∈ P,(x i-base) := by
    exact Finset.sum_congr rfl (fun i hi => abs_of_pos (positive i hi).1)
  have normN : (∑ i ∈ N,|x i-base|) = ∑ i ∈ N,(base-x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have neg := (negative i hi).1
    rw [abs_of_neg (show x i-base<0 by linarith)]
    ring
  have union : (∑ i ∈ N,|x i-base|)+(∑ i ∈ P,|x i-base|)=∑ i ∈ S,|x i-base| :=
    Finset.sum_sdiff (f:=fun i => |x i-base|) inS
  rw [normN,normP] at union
  have mass : (∑ i ∈ S,|x i-base|) ≤ 1+2*eps := by linarith
  calc
    _ ≤ ∑ i ∈ S,(q:ℝ)*|x i-base| := Finset.sum_le_sum weight
    _ = (q:ℝ)*(∑ i ∈ S,|x i-base|) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left mass qR.le

#print axioms weight_in_rational_fiber
end WilsonOneSided
