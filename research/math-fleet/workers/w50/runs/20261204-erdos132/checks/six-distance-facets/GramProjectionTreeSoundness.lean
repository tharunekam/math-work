import GramProjectionCore

namespace Erdos132.GramProjection

/-- The exhaustive tree includes every formally admissible list of distinct
per-hue interval indices. -/
theorem cover_append (P : Packet) (prior suffix : List Nat)
    (ok : cover P suffix.length prior=true)
    (admissible : ∀ i : Fin suffix.length,
      suffix[i] ∈ choices P (prior.length+i.val) (prior++suffix.take i.val)) :
    accepts P (prior++suffix)=true := by
  induction suffix generalizing prior with
  | nil => simpa [cover] using ok
  | cons a tail ih =>
    have h := admissible ⟨0,by simp⟩
    have picked : a ∈ choices P prior.length prior := by simpa using h
    have next := List.all_eq_true.mp ok a picked
    have result := ih (prior++[a]) next (by
      intro i
      have hj := admissible ⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩
      simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm 1 i.val] using hj)
    simpa [List.append_assoc] using result

end Erdos132.GramProjection
#print axioms Erdos132.GramProjection.cover_append
