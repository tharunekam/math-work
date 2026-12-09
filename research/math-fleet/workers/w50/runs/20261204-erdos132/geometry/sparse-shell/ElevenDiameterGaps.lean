module
prelude
public import Init.Data.Nat.Basic
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.Notation
public import Init.Tactics
@[expose] public section
namespace Erdos132.SparseOddStar
def triangleGaps (a b c : Nat) : Bool :=
  a+b+c != 11 || a == 0 || b == 0 || c == 0 ||
  (a == 3 && b == 4 && c == 4) || (a == 4 && b == 3 && c == 4) ||
  (a == 4 && b == 4 && c == 3)
def boundedGaps : Bool :=
  (List.range 5).all fun a => (List.range 5).all fun b =>
    (List.range 5).all fun c => triangleGaps a b c
theorem only_steps_three_four_four : boundedGaps = true := by decide
def possibleRank (k r : Nat) : Bool := k <= r && r <= k+2
def checkRanks : Bool :=
  (List.range 8).all fun r =>
    !(possibleRank 3 r && possibleRank 4 r) || r == 4 || r == 5
theorem only_ranks_four_five : checkRanks = true := by decide
#print axioms only_steps_three_four_four
#print axioms only_ranks_four_five
end Erdos132.SparseOddStar
