import FormalConjectures.Other.Rule30

-- Exact research scaffold. No proof of this proposition is claimed.
namespace MathFleetW21Rule30

def RootGoal : Prop :=
  ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ,
    ∀ t : ℕ, N ≤ t → Rule30.centerColumn (t + p) = Rule30.centerColumn t

end MathFleetW21Rule30
