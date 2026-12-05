import ResidualThirteenExample

namespace Erdos19Packing.ThirteenStarters

open ResidualThirteenExample

/-- Two triples and three pairs on the cyclic group of order thirteen. -/
def starters : List (List Nat) :=
  [[0, 1, 4], [3, 5, 10], [6, 7], [9, 12], [2, 11]]

/-- Test whether some starter translated by `t` has exactly the given points. -/
def isTranslate (A : List Nat) (t : Nat) : Bool :=
  starters.any fun B =>
    let translated := B.map fun x => (x + t) % 13
    A.all translated.contains && translated.all A.contains

/-- Each shift is paired with its support in the order of the residual example. -/
def coloredRows : List (List Nat × Nat) :=
  (rows.map Prod.fst).zip
    [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 10, 11, 12, 0, 1, 2,
     3, 4, 5, 6, 7, 8, 9, 7, 2, 8, 5, 3, 6, 11, 6, 9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The five starters are distinct and pairwise disjoint. Every one of the 32
supports is a translate of a starter by its assigned color, and intersecting
supports receive different colors. -/
theorem certificate :
    starters.eraseDups.length = 5 ∧
    (starters.all fun A => starters.all fun B =>
      A == B || !(A.any B.contains)) = true ∧
    coloredRows.length = 32 ∧ coloredRows.map Prod.fst = rows.map Prod.fst ∧
    (coloredRows.all fun r => r.2 < 13 && isTranslate r.1 r.2) = true ∧
    (coloredRows.all fun r => coloredRows.all fun s =>
      !conflicts r.1 s.1 || r.2 != s.2) = true := by
  decide

end Erdos19Packing.ThirteenStarters
