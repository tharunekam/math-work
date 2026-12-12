import Init

theorem n2xr_mixed_goal_sequence (b c : Bool) (x y z : Nat)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    (if b && c then x ≤ z else True) := by
  cases b <;> cases c <;> (simp_all;all_goals grind)

#print axioms n2xr_mixed_goal_sequence
