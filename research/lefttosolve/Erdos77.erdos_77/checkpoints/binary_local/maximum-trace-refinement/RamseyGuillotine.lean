import Mathlib.Data.Nat.Basic

namespace Erdos77PascalModel

/-- Numerical properties of the maximum total of h over guillotine
partitions of an integer rectangle. Zero rows or columns have no cuts. -/
structure GuillotineSpec (h U : ℕ → ℕ → ℕ) : Prop where
  major (a b : ℕ) : h a b≤U a b
  row_add (a c b : ℕ) : U a b+U c b≤U (a+c) b
  col_add (a b d : ℕ) : U a b+U a d≤U a (b+d)
  optimum (a b : ℕ) :
    U (a+1) (b+1)=h (a+1) (b+1) ∨
    (∃ x y : ℕ, (x+1)+(y+1)=a+1 ∧
      U (a+1) (b+1)=U (x+1) (b+1)+U (y+1) (b+1)) ∨
    (∃ x y : ℕ, (x+1)+(y+1)=b+1 ∧
      U (a+1) (b+1)=U (a+1) (x+1)+U (a+1) (y+1))

/-- Separate superadditive closure keeps precisely the +1 in the Ramsey
recurrence for the largest order of an avoiding graph. -/
theorem guillotine_preserves_pascal (h U : ℕ → ℕ → ℕ) (C : GuillotineSpec h U)
    (step : ∀ a b, h (a+1) (b+1)≤h a (b+1)+h (a+1) b+1) :
    ∀ a b, U (a+1) (b+1)≤U a (b+1)+U (a+1) b+1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ia =>
    intro b
    induction b using Nat.strong_induction_on with
    | h b ib =>
      rcases C.optimum a b with leaf | ⟨x,y,size,split⟩ | ⟨x,y,size,split⟩
      · have left := C.major a (b+1)
        have right := C.major (a+1) b
        have prior := step a b
        omega
      · have prior := ia y (by omega) b
        have whole := C.row_add (x+1) y (b+1)
        have far := C.row_add (x+1) (y+1) b
        rw [show x+1+y=a by omega] at whole
        rw [size] at far
        omega
      · have prior := ib y (by omega)
        have whole := C.col_add (a+1) (x+1) y
        have far := C.col_add a (x+1) (y+1)
        rw [show x+1+y=b by omega] at whole
        rw [size] at far
        omega

end Erdos77PascalModel

#print axioms Erdos77PascalModel.guillotine_preserves_pascal
