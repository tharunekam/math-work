import CircleSharedSpokes

namespace Erdos132.CircleOutlierBudget
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

noncomputable def popularPart (A : Finset Plane) (S : Finset ℝ) :=
  S.filter (fun d => A.card < pairMultiplicity A d)

/-- Compare two realized palettes with the actual canonical rare set.
Popular lengths in the second palette are charged only outside the first. -/
theorem old_new (A : Finset Plane) (O S : Finset ℝ) (oReal : O⊆spectrum A)
    (sReal : S⊆spectrum A) :
    O.card+S.card ≤ (rareDistances A).card+(popularPart A O).card+
      (popularPart A (S\O)).card+(O∩S).card := by
  classical
  let W := O ∪ S
  have real : W⊆spectrum A := union_subset oReal sReal
  have remaining : W.filter (fun d => ¬A.card < pairMultiplicity A d) ⊆ rareDistances A := by
    intro d hd
    obtain ⟨inside,low⟩ := mem_filter.mp hd
    have realized := real inside
    exact mem_filter.mpr ⟨realized,Erdos132.CollinearRare.realized_pos realized,le_of_not_gt low⟩
  have top : popularPart A W ⊆ popularPart A O ∪ popularPart A (S\O) := by
    intro d hd
    obtain ⟨inside,high⟩ := mem_filter.mp hd
    by_cases old : d∈O
    · exact mem_union_left _ (mem_filter.mpr ⟨old,high⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_union.mp inside).resolve_left old,old⟩,high⟩)
  have a := (card_le_card top).trans (card_union_le _ _)
  have b := card_le_card remaining
  have sum : (popularPart A W).card +
      (W.filter (fun d => ¬A.card < pairMultiplicity A d)).card=W.card :=
    by apply card_filter_add_card_filter_not
  have size : W.card+(O∩S).card=O.card+S.card := card_union_add_card_inter _ _
  omega

private theorem erase_loss (D : Finset ℝ) (r : ℝ) : D.card ≤ (D.erase r).card+1 := by
  by_cases h : r∈D
  · have drop := card_erase_of_mem h
    omega
  · rw [erase_eq_of_notMem h]
    omega

private theorem joint_cost (m k left right I : ℕ) (positive : 0<k) (small : 2*k≤m)
    (old : 2*((k+1)*left) ≤ 2*(2*k*I)+k*(k-1))
    (newer : 2*((m-k+1)*right) ≤ k*(k-1)) : left+right ≤ 2*I+(k-1) := by
  have one : 2*left≤4*I+(k-1) := by
    by_contra! h
    have contradict := Nat.mul_lt_mul_of_pos_left h (show 0<k+1 by omega)
    nlinarith only [contradict,old,Nat.zero_le I,Nat.zero_le (k-1)]
  have denom : k≤m-k+1 := by omega
  have two : 2*right≤k-1 := by
    by_contra! h
    have low := Nat.mul_lt_mul_of_pos_left h positive
    have transfer := Nat.mul_le_mul_right (2*right) denom
    nlinarith only [newer,low,transfer]
  omega

theorem core_realized (B X : Finset Plane) : spectrum B ⊆ spectrum (B∪X) := by
  classical
  intro d hd
  obtain ⟨q,hq,eq⟩ := mem_image.mp hd
  obtain ⟨b,c,ne⟩ := mem_offDiag.mp hq
  exact mem_image.mpr ⟨q,mem_offDiag.mpr ⟨mem_union_left _ b,mem_union_left _ c,ne⟩,eq⟩

theorem spokes_realized (B X : Finset Plane) (disjoint : Disjoint B X) {p : Plane} (hp : p∈X) :
    spokes B p ⊆ spectrum (B∪X) := by
  classical
  intro d hd
  obtain ⟨b,hb,eq⟩ := mem_image.mp hd
  have ne : b≠p := fun h => disjoint_left.mp disjoint hb (h.symm ▸ hp)
  exact mem_image.mpr ⟨(b,p),mem_offDiag.mpr ⟨mem_union_left _ hb,mem_union_right _ hp,ne⟩,eq⟩

/-- A palette of realized labels, together with every internal chord label,
differs from the global rare palette by at most the counted old and new
popular values. Both sums range over actual projected Euclidean lengths. -/
theorem palette_budget (B X : Finset Plane) (disjoint : Disjoint B X) (pos : 0<X.card)
    (o : Plane) (r : ℝ) (shell : ∀u∈B,dist u o=r) (small : 2*X.card≤B.card)
    (S : Finset ℝ) (sReal : S⊆spectrum (B∪X)) (I : ℕ)
    (old : (∑d ∈ (popularPart (B∪X) (spectrum B)).erase r, (cross B X d).card) ≤
      2*X.card*I)
    (newer : ∀d ∈ (popularPart (B∪X) (S \ (spectrum B))).erase r,
       (cross B X d).card ≤ 2*X.card) :
    ((spectrum B)∪S).card ≤ (rareDistances (B∪X)).card+2*I+X.card+1 := by
  classical
  let A := B∪X
  let O := spectrum B
  let L := (popularPart A O).erase r
  let J := (popularPart A (S\O)).erase r
  have oReal : O⊆spectrum A := core_realized B X
  have oldPopular (d : ℝ) (hd : d∈L) : A.card < pairMultiplicity A d :=
    (mem_filter.mp (mem_erase.mp hd).2).2
  have newPopular (d : ℝ) (hd : d∈J) : A.card < pairMultiplicity A d :=
    (mem_filter.mp (mem_erase.mp hd).2).2
  have absent (d : ℝ) (hd : d∈J) : d∉spectrum B :=
    (mem_sdiff.mp (mem_filter.mp (mem_erase.mp hd).2).1).2
  have oldCost := old_frequent B X disjoint o r shell L oldPopular
  change (∑d ∈ L,(cross B X d).card) ≤ 2*X.card*I at old
  have bound : 2*((X.card+1)*L.card) ≤ 2*(2*X.card*I)+X.card*(X.card-1) := by omega
  have newCost := new_frequent B X disjoint (by omega) J absent newer newPopular
  have joint := joint_cost B.card X.card L.card J.card I pos small bound newCost
  have loss := old_new A O S oReal sReal
  have one : (popularPart A O).card ≤ L.card+1 := erase_loss _ _
  have two : (popularPart A (S\O)).card ≤ J.card+1 := erase_loss _ _
  have size := card_union_add_card_inter O S
  change (O∪S).card ≤ (rareDistances A).card+2*I+X.card+1
  omega

end Erdos132.CircleOutlierBudget
#print axioms Erdos132.CircleOutlierBudget.old_new
#print axioms Erdos132.CircleOutlierBudget.palette_budget
