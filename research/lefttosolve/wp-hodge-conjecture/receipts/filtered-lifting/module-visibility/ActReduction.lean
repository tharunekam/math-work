module
prelude
public import W863PolarizedLifting
import all W863PolarizedLifting

public section

open W863PolarizedLifting

/-- These two judgmental equalities are exactly the unfoldings used by act_eq_mulVec. -/
example {n : Nat} (A : Matrix n 0) (x : Vec 0) (i : Fin n) : act A x i = 0 := rfl

example {n m : Nat} (A : Matrix n (m+1)) (x : Vec (m+1)) (i : Fin n) :
    act A x i = A i 0 * x 0 + act (m := m) (fun l j => A l j.succ)
      (fun j => x j.succ) i := rfl
