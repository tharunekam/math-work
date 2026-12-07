import Init.Omega

namespace FleetHelpers.EighteenBoundaryDescent

theorem at_least_three_sixteen (x : Nat) (h : 14 * 781 ≤ 17 * 643 + x) : 3 ≤ x := by omega
theorem at_least_four_fifteen (x : Nat) (h : 13 * 644 ≤ 16 * 523 + x) : 4 ≤ x := by omega
theorem required_fourteen (u : Nat) (h : 12 * 524 ≤ 14 * 419 + 421 + u) : 1 ≤ u := by omega
theorem required_fourteen_no_exception (u : Nat) (h : 12 * 524 ≤ 15 * 419 + u) : 3 ≤ u := by omega
theorem max_parent_has_two_holes (r : Int) (hr : r ≤ 6) (h : 33 ≤ 13 - r + 3*r + 6) : False := by omega
theorem at_least_six_exceptions (x : Int) (h : 3*19 ≤ 15*(19-15)+6-3*(9-x)) : 6 ≤ x := by omega
theorem at_least_two_exceptions (x : Int) (h : 3*20 ≤ 15*(20-15)+6-3*(9-x)) : 2 ≤ x := by omega
theorem no_five_as_three_four (u v : Nat) (h : 3*u+4*v=5) : False := by omega
theorem fork_cap (n2 n3 n4 n5 n6 : Nat)
    (count : n2+n3+n4+n5+n6=15)
    (arcs : 2*n2+3*n3+4*n4+5*n5+6*n6 ≤ 72) :
    n2+3*n3+6*n4+10*n5+15*n6 ≤ 160 := by
  apply Nat.le_of_not_gt
  intro h
  have deficit : 3*n3+4*n4+3*n5 ≤ 2 := by omega
  have h3 : n3 = 0 := by omega
  have h4 : n4 = 0 := by omega
  have h5 : n5 = 0 := by omega
  omega
theorem scalar_price (e h : Int) (hf : e-h≤253) (he : e≤275)
    (h272 : e=272 → 21≤h) (h273 : e=273 → 27≤h)
    (h274 : e=274 → 30≤h) (h275 : e=275 → 30≤h) :
    3*e-h≤795 := by omega

end FleetHelpers.EighteenBoundaryDescent
