import SparseRows

/-! Split the numerical work for a long row without changing its logical cut. -/

namespace Erdos28.Sparse53

theorem Form.addTo_append (m : ℤ) (t : Tree 13) (xs ys : Form) :
    Form.addTo m t (xs++ys) = Form.addTo m (Form.addTo m t xs) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons v rest ih =>
      rcases v with ⟨v,c⟩
      simp only [List.cons_append,Form.addTo]
      exact ih _

def coeffPiece (st : State) (m : ℤ) (xs : Form) : State :=
  ⟨Form.addTo m st.coeff xs,st.rhs⟩

def pay (st : State) (amount : ℤ) : State := ⟨st.coeff,st.rhs+amount⟩

theorem coeffPiece_append (st : State) (m : ℤ) (xs ys : Form) :
    coeffPiece st m (xs++ys) = coeffPiece (coeffPiece st m xs) m ys := by
  simp only [coeffPiece,Form.addTo_append]

/-- The two partial coefficient updates need no independent validity assumptions.
The right side is applied once, after both parts of the original row. -/
theorem step_split (st : State) (w : Weighted) (atTerm : ℕ) :
    st.step w =
      pay (coeffPiece (coeffPiece st (-w.mult) (w.row.terms.take atTerm))
        (-w.mult) (w.row.terms.drop atTerm)) (w.mult*w.row.rhs) := by
  unfold State.step pay coeffPiece
  rw [← Form.addTo_append,List.take_append_drop]

end Erdos28.Sparse53
