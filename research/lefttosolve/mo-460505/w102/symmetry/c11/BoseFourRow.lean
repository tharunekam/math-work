prelude
import Init.Data.Nat.Div.Basic
import Init.Data.List.Range
import Init.Data.List.Lemmas

namespace LobachevskyBoseFourRow

/-- The phase-zero tails and phase-one head of each nonvertical orbit. -/
def oriented : List (Nat × Nat × Nat) :=
  [(1,4,0), (2,5,0), (3,8,0), (6,7,0), (0,2,1), (3,4,1),
   (5,6,1), (7,8,1), (0,6,2), (1,3,2), (4,8,2), (5,7,2),
   (0,5,8), (1,6,8), (2,3,8), (4,7,8), (0,4,3), (1,5,3),
   (2,7,3), (6,8,3), (0,8,4), (1,7,4), (2,6,4), (3,5,4),
   (0,1,6), (2,8,6), (3,7,6), (4,5,6), (0,7,5), (1,8,5),
   (2,4,5), (3,6,5), (0,3,7), (1,2,7), (4,6,7), (5,8,7)]

noncomputable def blocks : List (List Nat) :=
  (List.range 9).map (fun i => [3*i, 3*i+1, 3*i+2]) ++
    oriented.flatMap fun (a,b,c) => (List.range 3).map fun t =>
      [3*a+t, 3*b+t, 3*c+(t+1)%3]

noncomputable def thirds (x y : Nat) : List Nat :=
  (blocks.filter (fun b => b.contains x && b.contains y)).flatMap
    (fun b => b.filter (fun z => z != x && z != y))

/-- Star 2 completes the first two seed points on rows 26 and 20 to row 21.
Star 6 completes the seed points on 62 and 60 to row 61.  Stars 0 and 1
then supply distinct neighbor rows 8 and 0, violating the four-row test. -/
theorem joins :
    (thirds 18 2, thirds 6 0, thirds 8 18, thirds 8 19) =
      ([5], [4], [26], [1]) := by decide

#print axioms joins
end LobachevskyBoseFourRow
