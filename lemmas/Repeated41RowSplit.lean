module
prelude
public import Init
public import Init.Data.List.Nat.Prod
public import Init.Data.List.Count
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

@[expose] public section
namespace Repeated41RowSplit

def ordinary (q : Nat) : Bool := decide (q ≠ 2 ∧ q ≠ 41)

/-- The exponents give the exact multiplicities in ordinary rows. -/
theorem split_list (L : List Nat) : L.prod =
    2^(L.count 2)*41^(L.count 41)*(L.filter ordinary).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons,ih]
    by_cases two : p=2
    · subst p
      simp [ordinary,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    · by_cases fortyOne : p=41
      · subst p
        simp [ordinary,Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]
      · simp [ordinary,two,fortyOne,
          Nat.mul_assoc,Nat.mul_comm]

end Repeated41RowSplit
#print axioms Repeated41RowSplit.split_list
