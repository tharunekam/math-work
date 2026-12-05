import Cases00
import Cases01
import Cases02
import Cases10
import Cases11
import Cases12
import Witness59

/-! The longest interval covered by one residue per prime through 59 has length 117. -/

namespace Fleet687.Exact59

private theorem blocked_zero : Blocked [(2,0)] := by
  apply blocked_of_all_residues _ 3 (by decide)
  intro r
  fin_cases r
  · exact blocked_p2r0_p3r0
  · exact blocked_p2r0_p3r1
  · exact blocked_p2r0_p3r2

private theorem blocked_one : Blocked [(2,1)] := by
  apply blocked_of_all_residues _ 3 (by decide)
  intro r
  fin_cases r
  · exact blocked_p2r1_p3r0
  · exact blocked_p2r1_p3r1
  · exact blocked_p2r1_p3r2

theorem no_cover_118 : ¬ Green46.IsCoveredByResidues 59 118 := by
  have blocked : Blocked [] := by
    apply blocked_of_all_residues _ 2 (by decide)
    intro r
    fin_cases r
    · exact blocked_zero
    · exact blocked_one
  rintro ⟨a, ha⟩
  apply blocked a (by simp [Agrees])
  intro m hm1 hm118
  exact ha m (Finset.mem_Icc.mpr ⟨hm1, hm118⟩)

/-- The finite Jacobsthal covering value for the 59-primorial. -/
theorem Y_fifty_nine : Erdos687.Y 59 = 117 := by
  rw [Erdos687.Y]
  refine IsGreatest.csSup_eq ⟨cover_117, ?_⟩
  intro y hy
  by_contra h
  obtain ⟨a, ha⟩ := hy
  apply no_cover_118
  refine ⟨a, fun m hm => ha m ?_⟩
  obtain ⟨hm1, hm118⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_Icc.mpr ⟨hm1, by omega⟩

end Fleet687.Exact59

#print axioms Fleet687.Exact59.no_cover_118
#print axioms Fleet687.Exact59.Y_fifty_nine
