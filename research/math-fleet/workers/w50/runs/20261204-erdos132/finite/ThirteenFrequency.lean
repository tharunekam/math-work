import OddScarceCore

namespace Erdos132.ThirteenFrequency

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

/-- The unordered multiplicity accounts for exactly half of the ordered
fibre. The orientation proof also covers an empty distance class. -/
theorem twice_frequency (A : Finset Plane) (d : ℝ) :
    2*pairMultiplicity A d = (A.offDiag.filter fun p => dist p.1 p.2=d).card := by
  classical
  obtain ⟨F,count,dis,split⟩ := Erdos132.ScarceColourCover.orient A d
  have both := congrArg Finset.card split
  rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective,count] at both
  omega

theorem total (A : Finset Plane) :
    2*(∑ t ∈ spectrum A, pairMultiplicity A t)=A.card*(A.card-1) := by
  classical
  rw [Finset.mul_sum]
  calc
    _ = ∑ t ∈ spectrum A, (A.offDiag.filter fun p => dist p.1 p.2=t).card :=
      sum_congr rfl fun t _ => twice_frequency A t
    _ = A.offDiag.card := by
      symm
      exact card_eq_sum_card_fiberwise (f := fun p : Plane × Plane => dist p.1 p.2)
        (fun p hp => mem_image_of_mem _ hp)
    _ = _ := by rw [offDiag_card,Nat.mul_sub]; simp

/-- If both rare colours attain the matching extremum, every one of the
other five lengths occurs exactly fourteen times. -/
theorem heavy_fourteen {A : Finset Plane} {u t d : ℝ}
    (size : A.card=13) (levels : (spectrum A).card=7)
    (ne : u≠t) (classes : rareDistances A={u,t})
    (mu : pairMultiplicity A u=4) (mt : pairMultiplicity A t=4)
    (realized : d∈spectrum A) (common : d∉rareDistances A) : pairMultiplicity A d=14 := by
  classical
  let H := spectrum A \ rareDistances A
  have sub : rareDistances A ⊆ spectrum A := filter_subset _ _
  have count := card_sdiff_add_card_eq_card sub
  have two : (rareDistances A).card=2 := by rw [classes]; simp [ne]
  have five : H.card=5 := by change (spectrum A \ rareDistances A).card=5; omega
  have hd : d∈H := mem_sdiff.mpr ⟨realized,common⟩
  have low (k : ℝ) (hk : k ∈ H) : 14 ≤ pairMultiplicity A k := by
    obtain ⟨live,heavy⟩ := mem_sdiff.mp hk
    by_contra! small
    exact heavy (mem_filter.mpr ⟨live,Erdos132.CollinearRare.realized_pos live,by omega⟩)
  have all := total A
  rw [size] at all
  have rare_cost : (∑ k ∈ rareDistances A, pairMultiplicity A k) = 8 := by
    rw [classes]; simp [ne,mu,mt]
  have partition : (∑ k ∈ H, pairMultiplicity A k) + ∑ k ∈ rareDistances A, pairMultiplicity A k =
      ∑ k ∈ spectrum A, pairMultiplicity A k := sum_sdiff sub
  have others := card_erase_of_mem hd
  have lower : (∑ _k ∈ H.erase d, (14:ℕ)) ≤ ∑ k ∈ H.erase d, pairMultiplicity A k :=
    sum_le_sum fun k hk => low k (mem_of_mem_erase hk)
  simp only [sum_const,nsmul_eq_mul] at lower
  have split := sum_erase_add (s := H) (f := fun k => pairMultiplicity A k) hd
  have own := low d hd
  omega

end Erdos132.ThirteenFrequency
#print axioms Erdos132.ThirteenFrequency.twice_frequency
#print axioms Erdos132.ThirteenFrequency.total
#print axioms Erdos132.ThirteenFrequency.heavy_fourteen
