import Init

namespace Erdos19Packing.ResidualThirteenExample

/-- The thirteen translates of each of two cyclic triples form a Steiner triple
system. Replace three triples by their constituent pairs and record a coloring. -/
def rows : List (List Nat × Nat) :=
  [([2, 3, 6], 2),
   ([3, 4, 7], 3),
   ([5, 6, 9], 5),
   ([6, 7, 10], 6),
   ([7, 8, 11], 7),
   ([8, 9, 12], 8),
   ([0, 9, 10], 9),
   ([1, 10, 11], 10),
   ([2, 11, 12], 11),
   ([0, 3, 12], 12),
   ([0, 2, 7], 10),
   ([1, 3, 8], 11),
   ([2, 4, 9], 12),
   ([3, 5, 10], 0),
   ([4, 6, 11], 1),
   ([5, 7, 12], 2),
   ([0, 6, 8], 3),
   ([1, 7, 9], 4),
   ([2, 8, 10], 5),
   ([3, 9, 11], 6),
   ([4, 10, 12], 7),
   ([0, 5, 11], 8),
   ([1, 6, 12], 9),
   ([0, 1], 1),
   ([0, 4], 5),
   ([1, 2], 3),
   ([1, 4], 0),
   ([1, 5], 6),
   ([2, 5], 1),
   ([4, 5], 4),
   ([4, 8], 2),
   ([5, 8], 9)]

def conflicts (x y : List Nat) : Bool :=
  x != y && x.any (fun p => y.contains p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The row data have a 13-coloring, nine pairs and 23 odd heavy supports.
Every point pair lies in exactly one support, and every support has at least
13 distinct neighbors. -/
theorem certificate :
    rows.length = 32 ∧
    (rows.filter fun r => r.1.length == 2).length = 9 ∧
    (rows.filter fun r => r.1.length == 3).length = 23 ∧
    (rows.map Prod.fst).eraseDups.length = rows.length ∧
    (rows.all fun r => r.1.eraseDups == r.1 && r.2 < 13 && r.1.all (· < 13)) = true ∧
    ((List.range 13).all fun x => (List.range 13).all fun y => x == y ||
      (rows.filter fun r => r.1.contains x && r.1.contains y).length == 1) = true ∧
    (rows.all fun r => 13 ≤ (rows.filter (fun s => conflicts r.1 s.1)).length) = true ∧
    (rows.all fun r => rows.all (fun s => !conflicts r.1 s.1 || r.2 != s.2)) = true := by
  decide

end Erdos19Packing.ResidualThirteenExample
