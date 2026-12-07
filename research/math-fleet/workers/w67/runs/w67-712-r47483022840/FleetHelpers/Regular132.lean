import Lean.Elab.Tactic.Omega
namespace W67.Regular132
theorem oneHoleFour (b k : Nat) (upper : k ≤ 2) (identity : 2 + 3 + k = 3*b) :
    b = 2 ∧ k = 1 := by omega
theorem oneHoleFive (b k : Nat) (upper : k ≤ 1) (identity : 2 + 4 + k = 3*b) :
    b = 2 ∧ k = 0 := by omega
theorem twoHolesFour (b k : Nat) (upper : k ≤ 2) (identity : 4 + 3 + k = 3*b) :
    b = 3 ∧ k = 2 := by omega
theorem twoHolesFive (b k : Nat) (upper : k ≤ 1) (identity : 4 + 4 + k = 3*b) :
    b = 3 ∧ k = 1 := by omega
theorem holeDegreeEquality (d rest : Nat) (lower : d ≥ 2) (otherEleven : rest ≥ 22)
    (sum : d + rest = 24) : d = 2 := by omega
theorem fiveRowCountImpossible (count : Nat) (countedAtTargets : count = 10*2 + 2*1)
    (countedAtSources : count = 2*5) : False := by omega
end W67.Regular132
