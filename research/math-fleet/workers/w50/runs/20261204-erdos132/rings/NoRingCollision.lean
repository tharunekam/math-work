import ExactRingPairCount
import RegularRingDifference

namespace Erdos132.NoRingCollision

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross crossSpectrum)
open Erdos132.RegularRingCross (Model)
open scoped Classical

private theorem empty_internal (A : Finset Plane) {d : ℝ} (positive : 0 < d) (missing : d ∉ spectrum A) :
    (cross A A d).card = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨product,len⟩ := mem_filter.mp h
  obtain ⟨xa,ya⟩ := mem_product.mp product
  have ne : x ≠ y := by
    intro e
    have z : (0:ℝ)=d := by simpa only [e,dist_self] using len
    exact positive.ne z
  exact missing (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨xa,ya,ne⟩,len⟩)

/-- A length belonging to neither internal spectrum has exactly its oriented
outer-to-inner multiplicity in the full two-polygon set. -/
theorem purely_cross (P : Model) (n m : ℕ) [NeZero n] [NeZero m] {d : ℝ}
    (positive : 0 < d) (left : d ∉ spectrum (P.outer n)) (right : d ∉ spectrum (P.inner m)) :
    pairMultiplicity (P.outer n ∪ P.inner m) d = (cross (P.outer n) (P.inner m) d).card := by
  rw [Erdos132.ExactRingPairCount.union_multiplicity _ _ (P.disjoint n m) positive,
    empty_internal _ positive left,empty_internal _ positive right] <;> simp

private theorem has_length (S : Finset Plane) (two : 2 ≤ S.card) : (spectrum S).Nonempty := by
  obtain ⟨x,xs,y,ys,ne⟩ := Finset.one_lt_card.mp two
  exact ⟨dist x y,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨xs,ys,ne⟩,rfl⟩⟩

/-- If no internal length equals any cross length, one internal chord and
one cross chord are distinct rare distances. Three total sites suffice. -/
theorem two_rare (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (size : 3 ≤ n+m)
    (separate : Disjoint (crossSpectrum (P.outer n) (P.inner m))
      (spectrum (P.outer n) ∪ spectrum (P.inner m))) :
    2 ≤ (rareDistances (P.outer n∪P.inner m)).card := by
  classical
  let A := P.outer n
  let B := P.inner m
  have pn := Nat.pos_of_ne_zero (NeZero.ne n)
  have pm := Nat.pos_of_ne_zero (NeZero.ne m)
  have nc : A.card=n := Erdos132.RegularRingCoordinates.polygon_card n P.center P.outerScale P.outer_ne
  have mc : B.card=m := Erdos132.RegularRingCoordinates.polygon_card m P.center P.base P.base_ne
  have disj : Disjoint A B := P.disjoint n m
  have internal : (spectrum A ∪ spectrum B).Nonempty := by
    by_cases ht : 2 ≤ n
    · obtain ⟨e,he⟩ := has_length A (by omega)
      exact ⟨e,mem_union_left _ he⟩
    · obtain ⟨e,he⟩ := has_length B (by omega)
      exact ⟨e,mem_union_right _ he⟩
  obtain ⟨e,ie⟩ := internal
  have no_cross : e ∉ crossSpectrum A B := fun he => disjoint_left.mp separate he ie
  have first : e ∈ rareDistances (A∪B) :=
    Erdos132.RegularRingDifference.internal_only P n m (mem_sdiff.mpr ⟨ie,no_cross⟩)
  obtain ⟨x,xa⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨y,yb⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  have xy : x ≠ y := fun eq => disjoint_left.mp disj xa (by simpa only [eq] using yb)
  let d := dist x y
  have positive : 0 < d := dist_pos.mpr xy
  have reached : d ∈ crossSpectrum A B := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨xa,yb⟩,rfl⟩
  have missing : d ∉ spectrum A ∪ spectrum B := disjoint_left.mp separate reached
  have count := purely_cross P n m positive (fun h => missing (mem_union_left _ h))
    (fun h => missing (mem_union_right _ h))
  change pairMultiplicity (A∪B) d = (cross A B d).card at count
  have g₁ := Nat.le_of_dvd pn (Nat.gcd_dvd_left n m)
  have g₂ := Nat.le_of_dvd pm (Nat.gcd_dvd_right n m)
  have upper : pairMultiplicity (A∪B) d ≤ (A∪B).card := by
    rw [count,card_union_of_disjoint disj,nc,mc]
    exact (P.cross_fiber_bound n m d).trans (by omega)
  have found : d ∈ spectrum (A∪B) := mem_image.mpr ⟨(x,y),mem_offDiag.mpr
    ⟨mem_union_left _ xa,mem_union_right _ yb,xy⟩,rfl⟩
  have last : d ∈ rareDistances (A∪B) := mem_filter.mpr ⟨found,Erdos132.CollinearRare.realized_pos found,upper⟩
  exact one_lt_card.mpr ⟨e,first,d,last,fun eq => no_cross (by simpa only [eq] using reached)⟩

end Erdos132.NoRingCollision
#print axioms Erdos132.NoRingCollision.purely_cross
#print axioms Erdos132.NoRingCollision.two_rare
