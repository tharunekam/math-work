import Init

namespace A087597.CenteredReverse

/-- Weight of each physical last digit for the two-predecessor case. -/
def weight : Nat → Nat
  | 0 | 9 => 11
  | 1 | 8 => 15
  | 2 | 7 => 18
  | 3 | 6 => 20
  | 4 | 5 => 21
  | _ => 0

/-- Zero distance has one predecessor; a positive distance allows the digit
   on each side only when it remains in the decimal alphabet. -/
def parentWeight (a d : Nat) : Nat :=
  if d = 0 then weight a else
    (if d ≤ a then weight (a-d) else 0) + weight (a+d)

theorem weight_bound (a d : Fin 10) : 21 * parentWeight a d ≤ 41 * weight a := by
  have table : (List.range 10).all (fun x => (List.range 10).all (fun y =>
      decide (21 * parentWeight x y ≤ 41 * weight x))) = true := by rfl
  have row := List.all_eq_true.mp table (a : Nat) (List.mem_range.mpr a.isLt)
  exact of_decide_eq_true (List.all_eq_true.mp row (d : Nat) (List.mem_range.mpr d.isLt))

end A087597.CenteredReverse

#print axioms A087597.CenteredReverse.weight_bound
