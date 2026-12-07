import PhysicalPathChecks
import PhysicalAll_seedMatching

namespace Erdos132.PhysicalMinorCertificate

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
