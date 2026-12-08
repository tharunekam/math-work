import FortyWitnesses

namespace Erdos142Interval90.FortyWitnesses

/-- Insert a physical site into a board represented by its characteristic function. -/
def insertPoint (chosen : Nat → Bool) (p i : Nat) : Bool := chosen i || (i == p)

/-- Every one-point extension inside the interval contains a four-term progression. -/
def Saturated (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ p, p < n → chosen p = false → ¬ Free (insertPoint chosen p) n

end Erdos142Interval90.FortyWitnesses
