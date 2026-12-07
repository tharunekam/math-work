import OrbitCollisionCount

namespace E138Regularity.Higher

/-- The exact four derivative shifts around a rectangle in the cyclic group,
listed in row order. -/
def cyclicRectangleShifts {n : Nat} (y y' x x' : Fin n) : List (Fin n) :=
  [y-x,y'-x,y-x',y'-x']

/-- In cyclic coordinates every repeated derivative shift lies on one of
four explicit three-coordinate slices. -/
theorem cyclic_rectangle_repeat_iff {n : Nat} [NeZero n] (y y' x x' : Fin n) :
    ¬(cyclicRectangleShifts y y' x x').Nodup ↔
      y=y' ∨ x' ∈ [x,x+(y'-y),x+(y-y')] := by
  simp only [cyclicRectangleShifts,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,List.nodup_nil,and_true,or_false]
  grind

/-- For every positive cyclic modulus n, at most 4n³ of the n⁴
rectangles have coincident derivative shifts. -/
theorem cyclic_rectangle_repeat_count (n : Nat) [NeZero n] :
    let xs := List.finRange n
    (xs.map (fun y => (xs.map (fun y' => (xs.map (fun x =>
      (xs.filter (fun x' => decide (¬(cyclicRectangleShifts y y' x x').Nodup))).length
      )).sum)).sum)).sum ≤ 4*n^3 := by
  intro xs
  have result := at_most_four_collision_slices xs (List.nodup_finRange n)
    (fun y y' x x' => decide (¬(cyclicRectangleShifts y y' x x').Nodup))
    (fun y y' x => x+(y'-y)) (fun y y' x => x+(y-y'))
    (fun y y' x x' yes => (cyclic_rectangle_repeat_iff y y' x x').mp (of_decide_eq_true yes))
  simpa only [xs,List.length_finRange] using result

end E138Regularity.Higher
