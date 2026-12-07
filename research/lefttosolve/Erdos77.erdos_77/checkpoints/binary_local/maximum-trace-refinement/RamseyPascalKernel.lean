import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos77PascalModel

/-- Integer numerator of a finitely truncated weighted binomial kernel. -/
def kernel (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => w 0
  | n+1,a,b => kernel w n a b+w (n+1)*a.choose (n+1)*b.choose (n+1)

theorem symmetric (w : ℕ → ℕ) (n a b : ℕ) : kernel w n a b=kernel w n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [kernel,ih]; ac_rfl

private theorem pascal_with_end (w : ℕ → ℕ) (small : ∀ i,w (i+1)≤w i) (n a b : ℕ) :
    kernel w n (a+1) (b+1)+w n*a.choose n*b.choose n ≤
      kernel w n a (b+1)+kernel w n (a+1) b := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    have low := Nat.mul_le_mul_right (b.choose n) (Nat.mul_le_mul_right (a.choose n) (small n))
    simp only [kernel]
    have id : w (n+1)*(a+1).choose (n+1)*(b+1).choose (n+1)+
        w (n+1)*a.choose (n+1)*b.choose (n+1) =
        w (n+1)*a.choose (n+1)*(b+1).choose (n+1)+
        w (n+1)*(a+1).choose (n+1)*b.choose (n+1)+w (n+1)*a.choose n*b.choose n := by
      rw [Nat.choose_succ_succ',Nat.choose_succ_succ']
      ring
    omega

/-- Every decreasing weight profile satisfies the full two-parameter
Pascal upper recurrence, before taking a ceiling. -/
theorem pascal (w : ℕ → ℕ) (small : ∀ i,w (i+1)≤w i) (n a b : ℕ) :
    kernel w n (a+1) (b+1)≤kernel w n a (b+1)+kernel w n (a+1) b := by
  have h := pascal_with_end w small n a b
  omega

private theorem square_bound (x y : ℕ) : (x+y)*(x+y)≤2*x*x+2*y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (d*d)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (d*d)]

private theorem four_with_end (w : ℕ → ℕ) (small : ∀ i,w (i+1)≤w i) (n a : ℕ) :
    kernel w n (a+1) (a+1)+2*(w n*a.choose n*a.choose n)≤4*kernel w n a a := by
  induction n with
  | zero => simp only [kernel,Nat.choose_zero_right,Nat.mul_one]; omega
  | succ n ih =>
    let u := a.choose (n+1)
    let v := a.choose n
    let b := w (n+1)
    have h := Nat.mul_le_mul_left b (square_bound v u)
    have old := Nat.mul_le_mul_right v (Nat.mul_le_mul_right v (small n))
    have lhs : b*((v+u)*(v+u))=b*(v+u)*(v+u) := (Nat.mul_assoc ..).symm
    have rhs : b*(2*v*v+2*u*u)=2*(b*v*v)+2*(b*u*u) := by ring
    rw [lhs,rhs] at h
    simp only [kernel,Nat.choose_succ_succ']
    change kernel w n (a+1) (a+1)+b*(v+u)*(v+u)+2*(b*u*u)≤
      4*(kernel w n a a+b*u*u)
    change b*v*v≤w n*v*v at old
    change kernel w n (a+1) (a+1)+2*(w n*v*v)≤4*kernel w n a a at ih
    omega

theorem fourfold_bound (w : ℕ → ℕ) (small : ∀ i,w (i+1)≤w i) (n a : ℕ) :
    kernel w n (a+1) (a+1)≤4*kernel w n a a := by
  have h := four_with_end w small n a
  omega

end Erdos77PascalModel

#print axioms Erdos77PascalModel.symmetric
#print axioms Erdos77PascalModel.pascal
#print axioms Erdos77PascalModel.fourfold_bound
