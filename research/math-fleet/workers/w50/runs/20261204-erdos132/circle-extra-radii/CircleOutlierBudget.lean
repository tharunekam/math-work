import PinnedIncidences
namespace Erdos132.CircleOutlierBudget
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross multiplicity_on_circle)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- An arbitrary palette charges only the actual ordered pairs of the finite
set. In particular a pair outside the circle is charged once per orientation
in the entire sum, not once for each candidate distance. -/
theorem palette_mass (A : Finset Plane) (L : Finset ℝ) :
    2*(∑d ∈ L,pairMultiplicity A d) ≤ A.card*(A.card-1) := by
  classical
  let D := L ∪ spectrum A
  have sub : L ⊆ D := subset_union_left
  have full : (∑d ∈ D,(edges A d).card) = A.offDiag.card := by
    symm
    apply card_eq_sum_card_fiberwise (f:=fun p : Plane × Plane => dist p.1 p.2)
    intro p hp
    exact mem_union_right _ (mem_image_of_mem _ hp)
  calc
    _ = ∑d ∈ L, (edges A d).card := by
      rw [mul_sum]
      exact sum_congr rfl (fun d _ => (twice_multiplicity A d).symm)
    _ ≤ ∑d ∈ D, (edges A d).card := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = A.offDiag.card := full
    _ = _ := by rw [offDiag_card,Nat.mul_sub]; simp

/-- This edge decomposition allows equal length labels in all three pieces. -/
theorem union_multiplicity (B X : Finset Plane) (d : ℝ) :
    pairMultiplicity (B ∪ X) d ≤ pairMultiplicity B d + pairMultiplicity X d + (cross B X d).card := by
  classical
  let T := cross B X d
  have sub : edges (B ∪ X) d ⊆ (edges B d ∪ edges X d) ∪ (T ∪ T.image Prod.swap) := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨off,eq⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp off
    rcases mem_union.mp hp with pb|px
    · rcases mem_union.mp hq with qb|qx
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨pb,qb,ne⟩,eq⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨pb,qx⟩,eq⟩))
    · rcases mem_union.mp hq with qb|qx
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(q,p),?_,rfl⟩))
        exact mem_filter.mpr ⟨mem_product.mpr ⟨qb,px⟩,(dist_comm q p).trans eq⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨px,qx,ne⟩,eq⟩))
  have swap : (T.image Prod.swap).card = T.card := card_image_of_injective _ Prod.swap_injective
  have e₁ := (card_le_card sub).trans (card_union_le _ _)
  have e₂ := card_union_le (edges B d) (edges X d)
  have e₃ := card_union_le T (T.image Prod.swap)
  rw [twice_multiplicity] at e₁
  rw [twice_multiplicity,twice_multiplicity] at e₂
  change pairMultiplicity (B ∪ X) d ≤ pairMultiplicity B d + pairMultiplicity X d + T.card
  omega

/-- Old frequent lengths need k+1 extra pairs each. The right-hand side
counts the observed old spokes over the whole palette and all pairs of X. -/
theorem old_frequent (B X : Finset Plane) (disjoint : Disjoint B X)
    (o : Plane) (r : ℝ) (circle : ∀u ∈ B,dist u o=r) (L : Finset ℝ)
    (popular : ∀d ∈ L,(B∪X).card < pairMultiplicity (B∪X) d) :
    2*((X.card+1)*L.card) ≤ 2*(∑d ∈ L,(cross B X d).card) + X.card*(X.card-1) := by
  classical
  have size := card_union_of_disjoint disjoint
  have one (d : ℝ) (hd : d∈L) : X.card+1 ≤ pairMultiplicity X d+(cross B X d).card := by
    have p := popular d hd
    have core := multiplicity_on_circle B o r d circle
    have total := union_multiplicity B X d
    omega
  have weighted := sum_le_sum one
  rw [sum_add_distrib] at weighted
  have constant : (∑_d ∈ L,(X.card+1)) = (X.card+1)*L.card := by simp [Nat.mul_comm]
  rw [constant] at weighted
  have allocated := palette_mass X L
  omega

/-- Outside-only frequent labels apart from the centre spoke each consume
at least m-k+1 pairs internal to X when their cross fibres are ≤2k. -/
theorem new_frequent (B X : Finset Plane) (disjoint : Disjoint B X) (small : X.card ≤ B.card)
    (L : Finset ℝ) (missing : ∀d ∈ L,d ∉ spectrum B)
    (crossBound : ∀d ∈ L,(cross B X d).card ≤ 2*X.card)
    (popular : ∀d ∈ L,(B∪X).card < pairMultiplicity (B∪X) d) :
    2*((B.card-X.card+1)*L.card) ≤ X.card*(X.card-1) := by
  classical
  have size := card_union_of_disjoint disjoint
  have zero (d : ℝ) (hd : d∈L) : pairMultiplicity B d=0 := by
    have absent : edges B d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨off,eq⟩ := mem_filter.mp hp
      exact missing d hd (mem_image.mpr ⟨p,off,eq⟩)
    have count := twice_multiplicity B d
    rw [absent,card_empty] at count
    omega
  have one (d : ℝ) (hd : d∈L) : B.card-X.card+1 ≤ pairMultiplicity X d := by
    have p := popular d hd
    have total := union_multiplicity B X d
    have core := zero d hd
    have bound := crossBound d hd
    omega
  have weighted := sum_le_sum one
  have constant : (∑_d ∈ L,(B.card-X.card+1)) = (B.card-X.card+1)*L.card := by simp [Nat.mul_comm]
  rw [constant] at weighted
  have allocated := palette_mass X L
  omega

end Erdos132.CircleOutlierBudget
#print axioms Erdos132.CircleOutlierBudget.palette_mass
#print axioms Erdos132.CircleOutlierBudget.union_multiplicity
#print axioms Erdos132.CircleOutlierBudget.old_frequent
#print axioms Erdos132.CircleOutlierBudget.new_frequent
