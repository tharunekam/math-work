module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import MovingConsecutiveGapProfiles

@[expose] public section
namespace Erdos41.OriginalMovingConsecutiveGapProfiles
open FullForwardGapCount

theorem strips (A : Set Nat) (B : NtupleCondition A 3) (p n : Nat)
    (floor : ∀ H : Nat, n ≤ H → H ≤ p * (A ∩ Set.Icc 1 H).ncard ^ 3) :
    ∃ L : Nat, 0 < L ∧ ∀ s : Nat, n ≤ s ^ 3 → p ≤ s ^ 3 → 0 < s →
      ∃ a : Nat, a ∈ A ∧ s ^ 3 < a ∧ a ≤ L * s ^ 3 ∧ ∀ i j : Nat,
        i ≤ s ^ 3 / (128 * L + 1) → j ≤ s ^ 3 / (128 * L + 1) →
        (128 * L) * (cumulative A (a + s ^ 3 - j)) ^ 3 * (a + i) ^ 2 <
          (128 * L - 16) * (cumulative A (a + i)) ^ 3 * (a + s ^ 3 - j) ^ 2 :=
  Erdos41.MovingConsecutiveGapProfiles.strips A B p n floor

end Erdos41.OriginalMovingConsecutiveGapProfiles
#print axioms Erdos41.OriginalMovingConsecutiveGapProfiles.strips
