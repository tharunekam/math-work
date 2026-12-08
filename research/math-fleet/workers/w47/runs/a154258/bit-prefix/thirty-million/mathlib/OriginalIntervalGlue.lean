module

public import ExactRepresentation
public import FourMExact

public section
namespace A154258.SegmentedPrimeCover

/-- A translated certificate extends the original registered theorem from the verified prefix. -/
theorem original_from_four_million {cap hi : Nat}
    (range : Covers cap 4004001 hi) (n : Nat) (lo : 5 ≤ n) (top : n ≤ hi) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  by_cases within : n ≤ 4004000
  · exact Bits.Cert4004000.Basis.exact_four_million_shells n lo within
  · obtain ⟨p,s,t,hp,odd,hs,ht,par,_,eq⟩ :=
      original_of_certified (range n (by omega) top)
    exact ⟨p,s,t,hp,odd,hs,ht,par,eq⟩

#print axioms original_from_four_million
end A154258.SegmentedPrimeCover
