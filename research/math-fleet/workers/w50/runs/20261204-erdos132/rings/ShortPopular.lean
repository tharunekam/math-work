import DiskClusters
import SeparatedCircles
import OMAReductions.R_erdos_132_R2

namespace Erdos132.ShortPopular

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 (card_sub_two_le_two_mul_sq multiplicity_pos)
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Realized lengths below a specified scale that each occur on more than n
unordered pairs in the entire configuration. -/
noncomputable def lengths (A : Finset Plane) (t : ℝ) : Finset ℝ :=
  (A.offDiag.image (fun p => dist p.1 p.2)).filter
    (fun d => d < t ∧ A.card < pairMultiplicity A d)

/-- The distances realized inside one small cluster are either globally rare
or globally frequent below the specified scale. Two distinct pins give a
quadratic bound on the number of sites in terms of those lengths. -/
theorem cluster (A S : Finset Plane) (t : ℝ) (inside : S ⊆ A)
    (small : ∀ x ∈ S, ∀ y ∈ S, dist x y < t) :
    S.card ≤ 2*((rareDistances A).card + (lengths A t).card)^2 + 2 := by
  classical
  by_cases large : 2 ≤ S.card
  · let D := S.offDiag.image (fun p => dist p.1 p.2)
    have subset : D ⊆ rareDistances A ∪ lengths A t := by
      intro d hd
      obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hd
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
      have realized : dist x y ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
        mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨inside hx,inside hy,ne⟩,rfl⟩
      by_cases few : pairMultiplicity A (dist x y) ≤ A.card
      · exact mem_union_left _ (mem_filter.mpr ⟨realized,multiplicity_pos realized,few⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨realized,small x hx y hy,lt_of_not_ge few⟩)
    have size := (card_le_card subset).trans (card_union_le _ _)
    have square := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left size 2)
    have raw : S.card - 2 ≤ 2*D.card^2 := card_sub_two_le_two_mul_sq S large
    omega
  · omega

/-- At every fixed relative length scale, this inequality holds for arbitrary
finite planar sets. The constant depends only on the relative scale. -/
theorem cardinal_bound (ε : ℝ) (pos : 0 < ε) :
    ∃ M : ℕ, ∀ (A : Finset Plane) (o : Plane) (r : ℝ), 0 < r →
      (∀ x ∈ A, dist x o ≤ r) →
      A.card ≤ M*(2*((rareDistances A).card + (lengths A (ε*r)).card)^2+2) := by
  obtain ⟨M,cover⟩ := Erdos132.DiskClusters.cover_bound ε pos
  exact ⟨M,fun A o r positive bounded => cover A o r _ positive bounded
    (fun S inside small => cluster A S (ε*r) inside small)⟩

/-- In any family with a bounded rare count and unbounded size, arbitrarily
many distinct lengths each occur on more than n pairs below every fixed
fraction of the enclosing radius. -/
theorem many_frequent (ε : ℝ) (pos : 0 < ε) (R k : ℕ) :
    ∃ N : ℕ, ∀ (A : Finset Plane) (o : Plane) (r : ℝ), N ≤ A.card → 0 < r →
      (∀ x ∈ A, dist x o ≤ r) → (rareDistances A).card ≤ R →
      k ≤ (lengths A (ε*r)).card := by
  obtain ⟨M,bound⟩ := cardinal_bound ε pos
  refine ⟨M*(2*(R+k)^2+2)+1,?_⟩
  intro A o r large positive bounded few
  by_contra! short
  have total := Nat.add_le_add few (Nat.le_of_lt short)
  have sq := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left total 2)
  have cap := Nat.mul_le_mul_left M (Nat.add_le_add_right sq 2)
  have n := bound A o r positive bounded
  omega

/-- Every one of these frequent lengths has a site with three or more partners
at that radius. The site may depend on the length. -/
theorem crowded_pin {A : Finset Plane} {t d : ℝ} (member : d ∈ lengths A t) :
    ∃ x ∈ A, 3 ≤ (A.filter fun y => dist y x = d).card := by
  classical
  obtain ⟨realized,_,often⟩ := mem_filter.mp member
  by_contra! sparse
  have rare := Erdos132.SeparatedCircles.short_rare A d
    (fun x hx => by
      apply Nat.le_of_lt_succ
      convert sparse x hx using 1 <;> congr 1 <;> ext y <;> simp) realized
  exact (not_lt_of_ge (mem_filter.mp rare).2.2) often

end Erdos132.ShortPopular

#print axioms Erdos132.ShortPopular.cluster
#print axioms Erdos132.ShortPopular.cardinal_bound
#print axioms Erdos132.ShortPopular.many_frequent
#print axioms Erdos132.ShortPopular.crowded_pin
