prelude
import Init.Data.List.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Tactics

namespace W247.ExteriorCliques

noncomputable section

/-- Vertices are the ten two-element subsets of a five-set, encoded as masks. -/
def vertices : List Nat := [3,5,9,17,6,10,18,12,20,24]

/-- Pair the first remaining vertex with any disjoint remaining two-set. -/
def perfectMatchings : Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _+1, [] => [[]]
  | n+1, a :: rest =>
    rest.flatMap (fun b =>
      if a &&& b == 0 then
        (perfectMatchings n (rest.filter (fun v => v != b))).map
          (fun M => (32*a+b) :: M)
      else [])

def allMatchings := perfectMatchings 5 vertices

theorem sixIntersectingPerfectMatchings :
    allMatchings.length = 6 ∧
    allMatchings.all (fun M => allMatchings.all
      (fun F => M.any (fun e => F.contains e))) = true := by decide +kernel

#print axioms sixIntersectingPerfectMatchings
end
end W247.ExteriorCliques
