module
public import OriginalIntervalGlue
public import Range4004001To10004000

public section
namespace A154258.SegmentedPrimeCover
theorem represent_10004000 : ∀ n : Nat, 5 ≤ n → n ≤ 10004000 → ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n :=
  original_from_four_million range_4004001_10004000
#print axioms represent_10004000
end A154258.SegmentedPrimeCover
