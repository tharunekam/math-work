import PhysicalMinorCatalogue

namespace Erdos132.PhysicalMinorCertificate

theorem segment_witness (cat : Catalogue) (atIndex : Nat → Graph) (start : Nat) (words : Array Nat)
    (grade : segment cat atIndex start words=true) {k : Nat}
    (lower : start≤k) (upper : k<start+words.size) :
    ∃w, check cat (atIndex k) w=true := by
  have h : (indices words.size).all (fun j => check cat (atIndex (start+j)) words[j]!)=true := grade
  have entry := List.all_eq_true.mp h (k-start) (List.mem_range.mpr (by omega))
  have e : start+(k-start)=k := by omega
  rw [e] at entry
  exact ⟨_,entry⟩

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.segment_witness
