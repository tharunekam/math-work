module

public import CircleIncidence

public section
namespace Erdos132.TwoLengthCover
open Finset EuclideanGeometry
open Erdos132.CircleIncidence (Plane sitesOn)
open scoped Classical

@[expose] noncomputable def orderedPairs (A : Finset Plane) (r : ℝ) : Finset (Plane × Plane) :=
  A.offDiag.filter (fun p => dist p.1 p.2 = r)

/-- A vertex cover for both distance graphs gives a point–circle incidence
bound for their combined ordered-pair count. -/
theorem ordered_pair_budget (A T : Finset Plane) {r s : ℝ} (hrs : r ≠ s)
    (cover : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (dist x y = r ∨ dist x y = s) → x ∈ T ∨ y ∈ T) :
    (orderedPairs A r).card + (orderedPairs A s).card ≤
      2 * (A.card + 2 * (2*T.card).choose 2) := by
  classical
  let I := T ×ˢ ({r,s} : Finset ℝ)
  let circle := fun i : Plane × ℝ => (⟨i.1,i.2⟩ : Sphere Plane)
  have inject : Set.InjOn circle (I : Set (Plane × ℝ)) := by
    intro i _ j _ h
    exact Prod.ext (congrArg Sphere.center h) (congrArg Sphere.radius h)
  let K := fun i : Plane × ℝ => (sitesOn A (circle i)).image (fun y => (i.1,y))
  let H := I.biUnion K
  have hh : H.card ≤ A.card + 2 * I.card.choose 2 := by
    calc
      _ ≤ ∑ i ∈ I, (K i).card := card_biUnion_le
      _ ≤ ∑ i ∈ I, (sitesOn A (circle i)).card := sum_le_sum (fun _ _ => card_image_le)
      _ ≤ _ := Erdos132.CircleIncidence.total_indexed_incidence_le A I circle inject
  have hmem (x y : Plane) (ht : x ∈ T) (hy : y ∈ A) (hr : dist x y = r ∨ dist x y = s) :
      (x,y) ∈ H := by
    apply mem_biUnion.mpr
    refine ⟨(x,dist x y), mem_product.mpr ⟨ht,by simpa using hr⟩,?_⟩
    apply mem_image.mpr
    refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,rfl⟩
    change dist y x = dist x y
    exact dist_comm _ _
  have dis : Disjoint (orderedPairs A r) (orderedPairs A s) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact hrs ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have inclusion : orderedPairs A r ∪ orderedPairs A s ⊆ H ∪ H.image Prod.swap := by
    rintro ⟨x,y⟩ h
    have hxy : (x,y) ∈ A.offDiag ∧ (dist x y = r ∨ dist x y = s) := by
      rcases mem_union.mp h with h'|h'
      · exact ⟨(mem_filter.mp h').1, Or.inl (mem_filter.mp h').2⟩
      · exact ⟨(mem_filter.mp h').1, Or.inr (mem_filter.mp h').2⟩
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy.1
    rcases cover x hx y hy ne hxy.2 with ht|ht
    · exact mem_union_left _ (hmem x y ht hy hxy.2)
    · apply mem_union_right
      exact mem_image.mpr ⟨(y,x),hmem y x ht hx (by simpa only [dist_comm y x] using hxy.2),rfl⟩
  have hsize : I.card = 2 * T.card := by simp [I,hrs,Nat.mul_comm]
  have hswap : (H.image Prod.swap).card ≤ H.card := card_image_le
  have htotal := (card_le_card inclusion).trans (card_union_le H (H.image Prod.swap))
  rw [card_union_of_disjoint dis] at htotal
  rw [hsize] at hh
  omega

end Erdos132.TwoLengthCover

#print axioms Erdos132.TwoLengthCover.ordered_pair_budget
