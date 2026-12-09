import Mathlib

namespace WilsonOneSided
open Finset

private theorem error_sum_le {ι : Type*} (T : Finset ι) (d : ι → ℝ)
    {q : ℕ} {eps : ℝ} (qpos : 0 < q) (epos : 0 < eps) (size : T.card ≤ q)
    (each : ∀ i ∈ T,d i ≤ eps/(q:ℝ)) : (∑ i ∈ T,d i) ≤ eps := by
  have qreal : 0 < (q:ℝ) := by exact_mod_cast qpos
  calc
    (∑ i ∈ T,d i) ≤ ∑ _i ∈ T,eps/(q:ℝ) := Finset.sum_le_sum each
    _ = (T.card:ℝ)*(eps/(q:ℝ)) := by simp
    _ ≤ (q:ℝ)*(eps/(q:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
    _ = eps := by field_simp

/-- A complete positive block sums to a strictly positive error at most ε. -/
theorem positive_block {ι : Type*} (S : Finset ι) (d : ι → ℝ) {q : ℕ} {eps : ℝ}
    (qpos : 0 < q) (epos : 0 < eps) (enough : q ≤ S.card)
    (each : ∀ i ∈ S,0 < d i ∧ d i ≤ eps/(q:ℝ)) :
    ∃ T ⊆ S, T.card=q ∧ 0 < (∑ i ∈ T,d i) ∧ (∑ i ∈ T,d i) ≤ eps := by
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq enough
  have some : T.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨T,sub,size,Finset.sum_pos (fun i hi => (each i (sub hi)).1) some,
    error_sum_le T d qpos epos size.le (fun i hi => (each i (sub hi)).2)⟩

/-- A group of points just below one fixed rational yields a forward fractional
part once its total deficit exceeds 1+ε. T has cardinality a multiple of the
denominator: the rational parts thus sum to an integer. -/
theorem negative_block {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℝ)
    {q : ℕ} {eps : ℝ} (qpos : 0 < q) (epos : 0 < eps) (small : eps < 1)
    (each : ∀ i ∈ S,0 < d i ∧ d i ≤ eps/(q:ℝ)) (heavy : 1+eps < (∑ i ∈ S,d i)) :
    ∃ U ⊆ S, q ∣ U.card ∧ 0 < 1-(∑ i ∈ U,d i) ∧ 1-(∑ i ∈ U,d i) ≤ eps ∧ U.Nonempty := by
  classical
  let candidates := S.powerset.filter (fun T => q ∣ T.card ∧ (∑ i ∈ T,d i) < 1)
  have empty : (∅ : Finset ι) ∈ candidates := by simp [candidates]
  obtain ⟨U,hU,hmax⟩ := candidates.exists_max_image Finset.card ⟨∅,empty⟩
  obtain ⟨hsub,hdiv,hunder⟩ := Finset.mem_filter.mp hU
  have inside : U ⊆ S := Finset.mem_powerset.mp hsub
  have enough : q ≤ (S\U).card := by
    by_contra! fewer
    have mass := error_sum_le (S\U) d qpos epos fewer.le
      (fun i hi => (each i (Finset.mem_sdiff.mp hi).1).2)
    have union : (∑ i ∈ S\U,d i)+(∑ i ∈ U,d i)=∑ i ∈ S,d i := Finset.sum_sdiff (f:=d) inside
    linarith
  obtain ⟨V,subV,sizeV⟩ := Finset.exists_subset_card_eq enough
  have contained : V ⊆ S := by
    intro i hi
    exact (Finset.mem_sdiff.mp (subV hi)).1
  have separate : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro i hu hv
    exact (Finset.mem_sdiff.mp (subV hv)).2 hu
  have sUV : (U∪V).card=U.card+q := by rw [Finset.card_union_of_disjoint separate,sizeV]
  have addition : (∑ i ∈ U∪V,d i)=(∑ i ∈ U,d i)+(∑ i ∈ V,d i) := Finset.sum_union separate
  have crossing : 1 ≤ ∑ i ∈ U∪V,d i := by
    by_contra! under
    have member : U∪V ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset inside contained),
       by rw [sUV]; exact dvd_add hdiv (dvd_refl q),under⟩
    have bound := hmax (U∪V) member
    omega
  have vmass := error_sum_le V d qpos epos sizeV.le (fun i hi => (each i (contained hi)).2)
  have gap : 1-(∑ i ∈ U,d i) ≤ eps := by linarith
  have some : U.Nonempty := by
    by_contra none
    have void : U=∅ := Finset.not_nonempty_iff_eq_empty.mp none
    simp only [void,Finset.sum_empty,sub_zero] at gap
    linarith
  exact ⟨U,inside,hdiv,by linarith,gap,some⟩

#print axioms positive_block
#print axioms negative_block
end WilsonOneSided
