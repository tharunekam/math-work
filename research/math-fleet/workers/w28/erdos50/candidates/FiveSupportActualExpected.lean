import Mathlib

def W28Expected : Prop :=
  ∀ r T b c m : ℕ, (r=1 ∨ r.Prime) → r≠2 → r≠5 → 0<b →
    (r=1 ∨ 0<c) → 4*m.totient=3*m+1 → 4*m.totient=2^T*5^b*r^c → False
