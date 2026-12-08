module
public import SharpOriginalBudget
public import FourMExact

public section
namespace A154258.SegmentedPrimeCover

/-- A budget covering every admissible shift up to the stated input range. -/
@[expose] def UniformBudget (cap hi : Nat) : Prop :=
  ∀ n : Nat, 5 ≤ n → n ≤ hi → OriginalBounded cap n

theorem bounded_of_smaller (n : Nat) (lo : 5 ≤ n) (small : n ≤ 196443) :
    OriginalBounded 196443 n := by
  obtain ⟨p,s,t,prime,odd,hs,ht,par,eq⟩ :=
    A154258.Bits.Cert4004000.Basis.exact_four_million_shells n lo (by omega)
  exact ⟨p,s,t,prime,odd,hs,ht,par,by omega,eq⟩

theorem uniform_budget_from_range {hi : Nat} (in_range : 17582216 ≤ hi)
    (cover : Covers 196443 196444 hi) (cap : Nat) :
    UniformBudget cap hi ↔ 196443 ≤ cap := by
  constructor
  · intro h
    exact (original_budget_17582216 cap).mp (h 17582216 (by decide) in_range)
  · intro hcap n lo bound
    have h : OriginalBounded 196443 n := by
      by_cases small : n ≤ 196443
      · exact bounded_of_smaller n lo small
      · exact original_of_certified (cover n (by omega) bound)
    obtain ⟨p,s,t,prime,odd,hs,ht,par,shift,eq⟩ := h
    exact ⟨p,s,t,prime,odd,hs,ht,par,Nat.le_trans shift hcap,eq⟩

#print axioms bounded_of_smaller
#print axioms uniform_budget_from_range
end A154258.SegmentedPrimeCover
