import EisensteinTerminalCount
import EisensteinSparseWinners

namespace Erdos132.EisensteinFamilyProfile

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinTerminalGrade Erdos132.EisensteinSparseCounts Erdos132.EisensteinSparseWinners
open Erdos132.EisensteinTerminalCount

/-- Each distinct grade has a realized nonzero squared distance. The last one
occurs in exactly one unordered edge per site, and each of the others occurs
at most once per three sites, in the explicit enumeration of all pairs. -/
theorem frequency_profile (m k : Nat) (valid : k≤m) :
    ∃ L : Int, L≠0 ∧ L∈norms m ∧ grade L=k ∧
      (if k=m then orientedCount m L/2=3*2^m else orientedCount m L/2≤2^m) := by
  by_cases final : k=m
  · subst k
    let w := List.replicate m false
    have hw : w.length=m := by simp [w]
    have side := equilateral w .origin .unit (by decide)
    rw [hw] at side
    have nz := norm_positive (encode w .origin) (encode w .unit)
      (fun eq => (by decide : Tip.origin≠.unit) (encode_unique w w _ _ rfl eq).2)
    rw [side] at nz
    have g := same_word_grade w .origin .unit (by decide)
    rw [side,hw] at g
    have occ := norm_mem m w w hw hw .origin .unit
    rw [side] at occ
    exact ⟨3^m,by omega,occ,g,by simpa using terminal_count m⟩
  · obtain ⟨L,nz,g,occ,bound⟩ := grade_winner m k (by omega)
    exact ⟨L,nz,occ,g,by simpa [final] using bound⟩

end Erdos132.EisensteinFamilyProfile

#print axioms Erdos132.EisensteinFamilyProfile.frequency_profile
