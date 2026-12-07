import Mathlib

namespace Erdos132.CircleGapBudget
open Finset
open scoped Classical

noncomputable def triangle (T : ℕ) :=
  ((range T) ×ˢ (range T)).filter (fun p => 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2<T)

private def ordered (q : (ℕ × ℕ) × Bool) : ℕ × ℕ :=
  if q.2 then (q.1.1,q.1.1+q.1.2) else (q.1.1+q.1.2,q.1.1)

/-- Complementing the triangular half of the table by endpoint reversal
gives two copies in the off-diagonal of {1,…,T−1}. -/
theorem twice_triangle (T : ℕ) : (triangle T).card*2 ≤ (T-1)*(T-2) := by
  classical
  let U := Ico 1 T
  let Q := triangle T ×ˢ (univ : Finset Bool)
  have maps : Set.MapsTo ordered (↑Q) (↑U.offDiag) := by
    rintro ⟨⟨i,j⟩,b⟩ h
    obtain ⟨inside,_⟩ := mem_product.mp h
    obtain ⟨_,ip,jp,sum⟩ := mem_filter.mp inside
    change 0<i at ip
    change 0<j at jp
    change i+j<T at sum
    apply mem_offDiag.mpr
    cases b <;> simp [ordered,U,mem_Ico] <;> omega
  have injective : (↑Q : Set ((ℕ × ℕ) × Bool)).InjOn ordered := by
    rintro ⟨⟨a,b⟩,s⟩ ha ⟨⟨c,d⟩,t⟩ hc equal
    have bpos : 0<b := (mem_filter.mp (mem_product.mp ha).1).2.2.1
    have dpos : 0<d := (mem_filter.mp (mem_product.mp hc).1).2.2.1
    cases s <;> cases t <;> simp [ordered,Prod.ext_iff] at equal ⊢ <;> omega
  have count := card_le_card_of_injOn ordered maps injective
  change (triangle T ×ˢ (univ : Finset Bool)).card ≤ (Ico 1 T).offDiag.card at count
  rw [card_product,card_univ,Fintype.card_bool,offDiag_card,Nat.card_Ico] at count
  calc
    _ ≤ (T-1)*(T-1)-(T-1) := count
    _ = _ := by rw [show T-2=(T-1)-1 by omega,Nat.mul_sub,Nat.mul_one]

/-- The gaps are indexed so repetitions retain their multiplicity. A fixed
positive integer vector can appear at most twice across both angle grids. -/
theorem count {ι : Type*} (S : Finset ι) (vector : ι → ℕ × ℕ) (T mass : ℕ)
    (threshold : 2 ≤ T)
    (positive : ∀x ∈ S, 0<(vector x).1 ∧ 0<(vector x).2)
    (twice : ∀p : ℕ × ℕ, (S.filter (fun x => vector x = p)).card ≤ 2)
    (total : (∑x ∈ S, ((vector x).1+(vector x).2)) ≤ mass) :
    S.card ≤ (T-1)*(T-2)+mass/T := by
  classical
  let L := S.filter (fun x => (vector x).1+(vector x).2<T)
  let H := S \ L
  have lo : L ⊆ S := filter_subset _ _
  have hi : H ⊆ S := sdiff_subset
  have maps (x : ι) (hx : x∈L) : vector x ∈ triangle T := by
    obtain ⟨hit,small⟩ := mem_filter.mp hx
    obtain ⟨one,two⟩ := positive x hit
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      one,two,small⟩
  have lc : L.card ≤ (triangle T).card*2 := calc
    _ = ∑p ∈ triangle T, (L.filter (fun x => vector x=p)).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑_p ∈ triangle T,2 := sum_le_sum (fun p _ =>
      (card_le_card (filter_subset_filter _ lo)).trans (twice p))
    _ = _ := by simp
  have hc : H.card*T ≤ mass := calc
    _ = ∑_x ∈ H,T := by simp
    _ ≤ ∑x ∈ H,((vector x).1+(vector x).2) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨inside,large⟩ := mem_sdiff.mp hx
      exact le_of_not_gt (fun small => large (mem_filter.mpr ⟨inside,small⟩))
    _ ≤ ∑x ∈ S,((vector x).1+(vector x).2) :=
      sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => Nat.zero_le _)
    _ ≤ mass := total
  have divide : H.card ≤ mass/T := (Nat.le_div_iff_mul_le (by omega : 0<T)).mpr hc
  have pieces : H.card+L.card=S.card := by
    rw [show H.card=S.card-L.card from card_sdiff_of_subset lo]
    exact Nat.sub_add_cancel (card_le_card lo)
  have light := lc.trans (twice_triangle T)
  omega

end Erdos132.CircleGapBudget
#print axioms Erdos132.CircleGapBudget.twice_triangle
#print axioms Erdos132.CircleGapBudget.count
