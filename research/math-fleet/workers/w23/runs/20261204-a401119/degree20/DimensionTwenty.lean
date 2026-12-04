import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwentyUpperCore
import FleetResearch.W23.A401119.TwentyPlateAlignment
import FleetResearch.W23.A401119.TwentyAnalyticTail
import FleetResearch.W23.A401119.TenExact
import FleetResearch.W23.A401119.Projection
import FleetResearch.W23.A401119.Inverse
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem twenty_all_reference_exclusions (i : ℕ) (hi : i<1299) : diffUnif 20 (twentyRefExponent i)≠4 := by
  by_cases h0 : i<1288
  · exact twenty_first_1288_excluded h0
  by_cases h1 : i<1298
  · exact twenty_agreement_tail_excluded (by omega) h1
  have he : i=1298 := by omega
  subst i
  exact twenty_final_reference_excluded

theorem twenty_residue_restrictions {d : ℕ}
    (hd : d∈(Finset.Icc 1 (2^20-2)).filter (fun j => Nat.gcd j (2^20-1)=1 ∧ diffUnif 20 j=4)) :
    tenGoodBit (d%1023)=true ∧ (d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14) := by
  have ht := ten_projection_mod_1023 (by decide : 0<20) (by decide) hd
  have h4 := unique_mod_fifteen_for_all_four_dimensions (by decide : 0<20) (by decide) hd
  have hm : d%15∈orbit 4 (d%15) := by
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_range.mpr (by decide),?_⟩
    change (2^0*(d%15))%15=d%15
    simp
  rw [h4,show orbit 4 14={7,11,13,14} by decide +kernel] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  exact ⟨(Finset.mem_filter.mp ht).2,hm⟩

theorem dimension_twenty_exact : a 20=3 := by
  apply le_antisymm _ (three_le_a_of_mod_eight_four (by decide) (by decide))
  exact twenty_count_upper_from_verified_classes (fun _ hd => twenty_residue_restrictions hd)
    twenty_all_reference_exclusions

end MathFleet.W23.A401119
