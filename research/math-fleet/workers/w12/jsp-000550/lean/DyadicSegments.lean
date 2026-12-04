import DyadicCoverage

namespace JSP550Dyadic

/-- Separately checked contiguous pieces combine without a gap in q. -/
theorem cover_append (L S Q : ℤ) (xs ys : List Hint) :
    cover L S Q (xs ++ ys) = (cover L S Q xs && cover L S (Q*2^xs.length) ys) := by
  induction xs generalizing Q with
  | nil => simp [cover]
  | cons x xs ih =>
    simp only [List.cons_append, cover, List.length_cons, ih, Bool.and_assoc]
    have h : 2*Q*2^xs.length = Q*2^(xs.length+1) := by rw [pow_succ]; ring
    rw [h]

#print axioms cover_append

theorem join_segments {L S Q : ℤ} {xs ys : List Hint}
    (hx : cover L S Q xs = true) (hy : cover L S (Q*2^xs.length) ys = true) :
    cover L S Q (xs ++ ys) = true := by rw [cover_append, hx, hy]; rfl

#print axioms join_segments
end JSP550Dyadic
