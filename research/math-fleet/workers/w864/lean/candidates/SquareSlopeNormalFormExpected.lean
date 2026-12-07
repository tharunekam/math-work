import OMAStatements.S_mse_3336724

def W864Expected : Prop :=
  ∀ a b g k : ℤ, 0 < a → 0 < b → 0 < g →
    ((1 + g*a^2) * (1 + g*b^2) = k^4+1 ↔
     ∃ t h : ℤ, 0 < t ∧ 0 < h ∧ g*h = t^2 ∧ a^2+b^2 = 2*a*b*t+h ∧ k^2 = g*a*b+t)
