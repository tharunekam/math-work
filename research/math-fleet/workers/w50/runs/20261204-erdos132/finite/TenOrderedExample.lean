import LatticeRareExamples

namespace Erdos132.TenOrderedExample

open Finset
open scoped Classical
open Erdos132.EisensteinTernary (Site)
open Erdos132.LatticeRareExamples
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def sites : Finset Site := ([(0,0),(1,-1),(-2,-1),(1,0),(-1,0),(-2,-2),(0,-2),(-1,-3),(-2,-3),(-1,-2)] : List Site).toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem count_table : sites.card=10 ∧ labels sites={1,3,4,7,9} ∧ rareLabels sites={3,4,9} ∧
    frequency sites 1=13 ∧ frequency sites 3=9 ∧ frequency sites 4=8 ∧
    frequency sites 7=12 ∧ frequency sites 9=3 := by decide

theorem exact_profile :
    (physical sites).card=10 ∧
    (physical sites).offDiag.image (fun p => dist p.1 p.2)=({1,3,4,7,9} : Finset ℕ).image lengthOf ∧
    rareDistances (physical sites)=({3,4,9} : Finset ℕ).image lengthOf ∧
    pairMultiplicity (physical sites) (lengthOf 7)=12 ∧
    pairMultiplicity (physical sites) (lengthOf 9)=3 := by
  obtain ⟨n,l,r,_,_,_,p,q⟩ := count_table
  rw [physical_lengths,physical_rare,physical_frequency,physical_frequency,l,r,p,q]
  simp [physical,n]

/-- Among the five actual distances only the diameter exceeds √7. The √7 class has
twelve unordered pairs on ten sites. -/
theorem unique_larger :
    ((physical sites).offDiag.image (fun p => dist p.1 p.2)).filter (fun d => lengthOf 7<d) =
      {lengthOf 9} := by
  classical
  rw [exact_profile.2.1]
  have increasing : StrictMono lengthOf := by
    intro a b h
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg a) (by exact_mod_cast h)
  ext d
  constructor
  · intro h
    obtain ⟨mem,above⟩ := mem_filter.mp h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp mem
    have large : 7<k := increasing.lt_iff_lt.mp above
    simp only [mem_insert,mem_singleton] at hk
    have nine : k=9 := by omega
    simp [nine]
  · intro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨9,by simp,rfl⟩,increasing (by decide)⟩

end Erdos132.TenOrderedExample
#print axioms Erdos132.TenOrderedExample.count_table
#print axioms Erdos132.TenOrderedExample.exact_profile
#print axioms Erdos132.TenOrderedExample.unique_larger
