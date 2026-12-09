module
prelude
public import Mathlib.Data.Finset.Insert

@[expose] public section
namespace Force8191MembershipCheck
def core : Finset ℕ := {3,5,7,13,127,163,1303,3301,3361}
theorem mem_core_of_list {p : ℕ}
    (hp : p ∈ ([3,5,7,13,127,163,1303,3301,3361] : List ℕ)) : p ∈ core := by
  simpa only [core, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false] using hp

theorem large {p : ℕ} (hpc : p ∉ core)
    (hsmall : p ≤ 5641 → p ∈ ([3,5,7,13,127,163,1303,3301,3361] : List ℕ)) : 5641 < p :=
  lt_of_not_ge (fun hle => hpc (mem_core_of_list (hsmall hle)))

end Force8191MembershipCheck
#print axioms Force8191MembershipCheck.large
