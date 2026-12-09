module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
@[expose] public section
theorem UniformBinary.q_ne_of_large {q d Z z : Nat} (shape : q=4*d+1)
    (above : Z<d) (small : z≤Z) : q≠z := by omega
