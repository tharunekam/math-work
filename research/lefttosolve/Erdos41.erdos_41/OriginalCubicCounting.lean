module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedCubicCounting

@[expose] public section
namespace Erdos41.OriginalCubicCounting
open Set

/-- The actual positive count from Erdős 41 has a cofinal cubic shortfall. -/
theorem elliptic_cofinal (A : Set Nat) (B : NtupleCondition A 3) (inf : A.Infinite) (n : Nat) :
    ∃ N, n ≤ N ∧ 1544247915653983 * (A ∩ Icc 1 N).ncard^3 < 1000000000000000 * N :=
  UnfoldedCubicDeadline.elliptic_cofinal A B inf n

/-- At a shifted cube the count is strictly below its one-based rank. -/
theorem shifted_45 (A : Set Nat) (B : NtupleCondition A 3) (inf : A.Infinite) :
    ∃ m : Nat, 0 < m ∧ m ≤ 2^45 ∧ (A ∩ Icc 1 ((m + 17769884893)^3)).ncard < m :=
  UnfoldedCubicDeadline.shifted_45 A B inf

/-- Some cube in this finite window has fewer than its cube root many sites. -/
theorem counting_cube_window_88 (A : Set Nat) (B : NtupleCondition A 3) (inf : A.Infinite) :
    ∃ m : Nat, 2^69 < m ∧ m ≤ 2^88 ∧ (A ∩ Icc 1 (m^3)).ncard < m :=
  UnfoldedCubicDeadline.counting_cube_window_88 A B inf

end Erdos41.OriginalCubicCounting
#print axioms Erdos41.OriginalCubicCounting.elliptic_cofinal
#print axioms Erdos41.OriginalCubicCounting.shifted_45
#print axioms Erdos41.OriginalCubicCounting.counting_cube_window_88
