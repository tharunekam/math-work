import AmbientPairCharge

namespace Erdos132.FreshDistanceBudget

open Finset FrequentInsertion AmbientPairCharge
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- All realized lengths of the larger set that were absent from the base. -/
noncomputable def fresh (B A : Finset Plane) := labels A \ labels B

/-- Globally rare lengths absent from the base. -/
noncomputable def rareFresh (B A : Finset Plane) := rareDistances A \ labels B

theorem labels_mono {B A : Finset Plane} (sub : B ⊆ A) : labels B ⊆ labels A := by
  intro d hd
  obtain ⟨⟨x,y⟩,h,e⟩ := mem_image.mp hd
  obtain ⟨xb,yb,ne⟩ := mem_offDiag.mp h
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub xb,sub yb,ne⟩,e⟩

theorem count (B A : Finset Plane) (sub : B ⊆ A) :
    (A.card+1)*(fresh B A).card ≤
      A.card*(rareFresh B A).card+(A\B).card*B.card+RelativeMirrorBudget.triangular (A\B).card := by
  classical
  let P := fresh B A
  let F := P.filter (fun d => A.card < pairMultiplicity A d)
  let S := P.filter (fun d => ¬ A.card < pairMultiplicity A d)
  have sEq : S = rareFresh B A := by
    ext d
    constructor
    · intro hd
      obtain ⟨dp,small⟩ := mem_filter.mp hd
      obtain ⟨da,db⟩ := mem_sdiff.mp (show d ∈ labels A \ labels B from dp)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨da,CollinearRare.realized_pos da,by omega⟩,db⟩
    · intro hd
      obtain ⟨ha,db⟩ := mem_sdiff.mp hd
      obtain ⟨da,_,small⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨da,db⟩,by omega⟩
  have capF : (A.card+1)*F.card ≤ mass A F := by
    calc
      (A.card+1)*F.card = ∑ _d ∈ F, (A.card+1) := by simp [Nat.mul_comm]
      _ ≤ mass A F := sum_le_sum (fun d hd => (mem_filter.mp hd).2)
  have capS : S.card ≤ mass A S := by
    calc
      S.card = ∑ _d ∈ S, 1 := by simp
      _ ≤ mass A S := by
        apply sum_le_sum
        intro d hd
        have dp : d ∈ P := (mem_filter.mp hd).1
        exact CollinearRare.realized_pos (mem_sdiff.mp dp).1
  have split : mass A F + mass A S = mass A P := sum_filter_add_sum_filter_not _ _ _
  have cards : F.card + S.card = P.card := card_filter_add_card_filter_not _
  have pay : (A.card+1)*P.card ≤ A.card*S.card+mass A P := by
    rw [← cards, Nat.mul_add]
    nlinarith only [capF, capS, split]
  have zero : mass B P=0 := sum_eq_zero (fun d hd => FrequentInsertion.absent (mem_sdiff.mp hd).2)
  have cover : B ∪ (A\B) = A := by
    ext x
    constructor
    · intro hx
      exact (mem_union.mp hx).elim sub (fun hs => (mem_sdiff.mp hs).1)
    · intro hx
      by_cases xb : x∈B
      · exact mem_union_left _ xb
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,xb⟩)
  have total := append_bound B (A\B) P
  rw [cover,zero,zero_add] at total
  rw [sEq] at pay
  change (A.card+1)*P.card ≤ _
  omega

end Erdos132.FreshDistanceBudget
#print axioms Erdos132.FreshDistanceBudget.labels_mono
#print axioms Erdos132.FreshDistanceBudget.count
