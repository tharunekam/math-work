namespace E107Optimized
open Fleet107

def clauseListEq : List Clause → List Clause → Bool
  | [], [] => true
  | a :: as, b :: bs => ((a.pos == b.pos) && (a.neg == b.neg)) && clauseListEq as bs
  | _, _ => false

theorem clauseListEq_sound {xs ys : List Clause}
    (h : clauseListEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [clauseListEq] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [clauseListEq] at h
      | cons y ys =>
          cases x with
          | mk xp xn =>
              cases y with
              | mk yp yn =>
                  simp only [clauseListEq, Bool.and_eq_true] at h
                  have hp : xp = yp := by simpa using h.1.1
                  have hn : xn = yn := by simpa using h.1.2
                  have hx : (⟨xp, xn⟩ : Clause) = ⟨yp, yn⟩ := by
                    cases hp
                    cases hn
                    rfl
                  rw [hx, ih h.2]

end E107Optimized
