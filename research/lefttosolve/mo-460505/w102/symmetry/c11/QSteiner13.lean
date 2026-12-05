prelude
import Init.Data.AC
import Init.Data.Nat.Div.Basic
import Init.Data.List.Range
import Init.Data.List.Lemmas

namespace LobachevskyQSteiner13

def pointsOnLine (q : Nat) := 1 + q + q * q
def pointsInFiveSpace (q : Nat) := 1 + q + q * q + q * (q * q) + q * (q * (q * q))

theorem only_dimension :
    (List.range 13).filter (fun n => decide (3 < n) && (n-1)%2 == 0 &&
      10%(n-3) == 0) = [5] := by decide

theorem square_bound (q : Nat) (positive : 0 < q) : pointsInFiveSpace q < pointsOnLine q ^ 2 := by
  have expand : pointsOnLine q ^ 2 = pointsInFiveSpace q + (q + q*q + q*q + q*(q*q)) := by
    unfold pointsInFiveSpace pointsOnLine
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    ac_rfl
  rw [expand]
  apply Nat.lt_add_of_pos_right
  exact Nat.lt_of_lt_of_le positive (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

#print axioms only_dimension
#print axioms square_bound
end LobachevskyQSteiner13
