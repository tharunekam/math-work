import PhysicalCatalogueCore
import PhysicalAll_seedPath
import PhysicalAll_seedMatching
import PhysicalAll_n5
import PhysicalAll_n6
import PhysicalAll_n7
import PhysicalAll_n8
import PhysicalAll_n9

namespace Erdos132.PhysicalMinorCertificate

/-- The complete bounded kernel family; every possible next adjacency row
receives a checked certificate. -/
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

theorem certified : CertifiedRows := ⟨all_seedPath_0,all_seedMatching_0,all_extensions⟩

theorem induction (B : Nat→Graph→Prop)
    (accepted : ∀n g w, B n g → check catalogue g w=true →
      ∃i, i<width n ∧ B n (present n i))
    (extendable : ∀n i, 5≤n → n≤9 → i<width n → B n (present n i) →
      ∃k, k<2^n ∧ B (n+1) (extend (present n i) k))
    (no_terminal : ∀i, i<width 10 → ¬B 10 (present 10 i))
    (initial : (∃k<128, B 5 (seed false k)) ∨ (∃k<4096, B 6 (seed true k))) : False := certified.induction B accepted extendable no_terminal initial

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.all_extensions
#print axioms Erdos132.PhysicalMinorCertificate.certified
#print axioms Erdos132.PhysicalMinorCertificate.induction
