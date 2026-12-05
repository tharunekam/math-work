import Init

namespace Erdos19Packing.AffineMixedExample

/-- Seventeen complete lines of the affine plane of order four and the
eighteen pairs replacing its remaining three lines. Each row records the
nonzero XOR translation stabilizing its support. -/
def rows : List (List Nat × Nat) :=
  [([0, 4, 8, 12], 4),
   ([0, 5, 10, 15], 5),
   ([0, 6, 11, 13], 6),
   ([0, 7, 9, 14], 7),
   ([1, 5, 9, 13], 4),
   ([1, 6, 8, 15], 7),
   ([1, 7, 10, 12], 6),
   ([2, 4, 9, 15], 6),
   ([2, 6, 10, 14], 4),
   ([2, 7, 8, 13], 5),
   ([3, 4, 10, 13], 7),
   ([3, 5, 8, 14], 6),
   ([3, 6, 9, 12], 5),
   ([3, 7, 11, 15], 4),
   ([4, 5, 6, 7], 1),
   ([8, 9, 10, 11], 1),
   ([12, 13, 14, 15], 1),
   ([0, 1], 1),
   ([0, 2], 2),
   ([0, 3], 3),
   ([1, 2], 3),
   ([1, 3], 2),
   ([2, 3], 1),
   ([1, 4], 5),
   ([1, 11], 10),
   ([1, 14], 15),
   ([4, 11], 15),
   ([4, 14], 10),
   ([11, 14], 5),
   ([2, 5], 7),
   ([2, 11], 9),
   ([2, 12], 14),
   ([5, 11], 14),
   ([5, 12], 9),
   ([11, 12], 7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The two ranks both exceed the number of ground points. Every support
contains distinct points from 0 through 15 and is fixed by its listed
translation. Every pair of distinct ground points lies in exactly one
support, and intersecting distinct supports receive different colors. -/
theorem certificate :
    ((rows.filter fun r => r.1.length == 2).length = 18) ∧
    ((rows.filter fun r => r.1.length == 4).length = 17) ∧
    (rows.all fun r => r.1.eraseDups == r.1 && (0 < r.2 && r.2 < 16) &&
      r.1.all (fun x => (x < 16) && r.1.contains (x ^^^ r.2))) = true ∧
    ((List.range 16).all fun x => (List.range 16).all fun y =>
      x == y || (rows.filter fun r => r.1.contains x && r.1.contains y).length == 1) = true ∧
    (rows.all fun r => rows.all fun s => r.1 == s.1 || r.2 != s.2 ||
      r.1.all (fun x => !s.1.contains x)) = true := by
  decide

end Erdos19Packing.AffineMixedExample
