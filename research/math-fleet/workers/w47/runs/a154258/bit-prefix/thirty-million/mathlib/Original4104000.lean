module

public import OriginalIntervalGlue
public import Checked4004001

public section
namespace A154258.SegmentedPrimeCover

theorem original_through_4104000 (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 4104000) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n :=
  @original_from_four_million 196443 4104000 B4004001.covers_inputs n lo hi

#print axioms original_through_4104000
end A154258.SegmentedPrimeCover
