import PhysicalPathRows
import PhysicalAll_seedPath
import PhysicalAll_n5
import PhysicalAll_n6
import PhysicalAll_n7
import PhysicalAll_n8
import PhysicalAll_n9

namespace Erdos132.PhysicalMinorCertificate

/-- The finite certificates cover every possible next adjacency row. -/
theorem all_extensions (n i k : Nat) (low : 5≤n) (high : n≤9)
    (row : i<width n) (next : k<2^n) :
    ∃w,check catalogue (extend (present n i) k) w=true := by
  have cases : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact extend_n5 i k row next
  · exact extend_n6 i k row next
  · exact extend_n7 i k row next
  · exact extend_n8 i k row next
  · exact extend_n9 i k row next

theorem path_verified : PathRows := ⟨all_seedPath_0,all_extensions⟩

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.all_extensions
#print axioms Erdos132.PhysicalMinorCertificate.path_verified
