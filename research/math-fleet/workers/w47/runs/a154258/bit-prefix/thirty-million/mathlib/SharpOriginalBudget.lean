module
public import SharpOriginalLower
public import SharpWitness

public section
namespace A154258.SegmentedPrimeCover
theorem original_budget_17582216 (cap : Nat) : OriginalBounded cap 17582216 ↔ 196443 ≤ cap := by
  constructor
  · rintro ⟨p,s,t,prime,_,hs,ht,_,budget,eq⟩
    exact Nat.le_trans (least_original_shift prime hs ht eq) budget
  · intro hcap
    obtain ⟨p,s,t,prime,odd,hs,ht,par,budget,eq⟩ := @original_of_core 196443 17582216 attained_17582216
    exact ⟨p,s,t,prime,odd,hs,ht,par,Nat.le_trans budget hcap,eq⟩

#print axioms least_original_shift
#print axioms original_budget_17582216
end A154258.SegmentedPrimeCover
