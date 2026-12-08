module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Basic
import Init.Omega
public section
namespace GlobalMod8Arithmetic

theorem bad_of_not_good (p : Nat) (parity : p % 2 = 1) (hn : ¬ (p % 8 = 1 ∨ p % 8 = 3)) :
    p % 8 = 5 ∨ p % 8 = 7 := by omega

theorem product_residue (l : List Nat)
    (good : ∀ p : Nat, List.Mem p l → p % 8 = 1 ∨ p % 8 = 3) :
    l.prod % 8 = 1 ∨ l.prod % 8 = 3 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := good a (List.Mem.head _)
    have hl := ih (fun p hp => good p (List.Mem.tail _ hp))
    rw [List.prod_cons, Nat.mul_mod]
    cases ha with
    | inl ha => cases hl with
      | inl hl => rw [ha, hl] <;> decide
      | inr hl => rw [ha, hl] <;> decide
    | inr ha => cases hl with
      | inl hl => rw [ha, hl] <;> decide
      | inr hl => rw [ha, hl] <;> decide


#print axioms bad_of_not_good
#print axioms product_residue
end GlobalMod8Arithmetic
