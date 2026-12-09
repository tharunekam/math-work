module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
@[expose] public section
theorem UniformBinary.odd_of_double {v m : Nat} (h : v%4=2) (eqn : v=2*m) :
    m%2=1 := by omega
