import Lean.Elab.Tactic.Omega

namespace LobachevskyQSteiner13

def pointsOnLine (q : Nat) := 1 + q + q * q
def pointsInFiveSpace (q : Nat) := 1 + q + q * q + q * (q * q) + q * (q * (q * q))

/-- Dimensions of a proper plane subject to the two spread partitions. -/
theorem only_dimension :
    ∀ n : Fin 13, 3 < n.val → 2 ∣ n.val - 1 → (n.val - 3) ∣ 10 → n.val = 5 := by
  decide

/-- A five-dimensional vector space has fewer projective points than the square
of the number of projective points in a three-dimensional vector space. -/
theorem square_bound (q : Nat) (positive : 0 < q) : pointsInFiveSpace q < pointsOnLine q ^ 2 := by
  unfold pointsOnLine pointsInFiveSpace
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_mul,
    Nat.mul_add, Nat.mul_assoc, Nat.one_mul, Nat.mul_one]
  omega

#print axioms only_dimension
#print axioms square_bound

end LobachevskyQSteiner13
