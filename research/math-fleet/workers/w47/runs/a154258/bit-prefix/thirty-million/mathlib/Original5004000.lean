module

public import OriginalIntervalGlue
public import Join4004001To5004000

public section
namespace A154258.SegmentedPrimeCover

theorem original_through_5004000 (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 5004000) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n :=
  @original_from_four_million 196443 5004000 covers_4004001_5004000 n lo hi

#print axioms original_through_5004000
end A154258.SegmentedPrimeCover
