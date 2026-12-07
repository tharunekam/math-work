module
prelude
public import Init.ByCases
public import Init.Data.List.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section

namespace Erdos77BlockSquares

def squares (L : List Nat) : Nat := (L.map fun a => a*a).sum

private theorem two_product (a b : Nat) : a*b+b*a≤a*a+b*b := by
  by_cases h : a≤b
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_le h))
    simp only [Nat.add_mul,Nat.mul_add]
    omega

private theorem cross (a : Nat) (L : List Nat) :
    a*L.sum+L.sum*a ≤ L.length*(a*a)+squares L := by
  induction L with
  | nil => simp [squares]
  | cons b L ih =>
    have h := two_product a b
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,squares,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Cauchy--Schwarz for an arbitrary finite list of nonnegative integer block sizes. -/
theorem sum_square_bound (L : List Nat) : L.sum*L.sum≤L.length*squares L := by
  induction L with
  | nil => simp [squares]
  | cons a L ih =>
    have h := cross a L
    simp only [List.sum_cons,List.length_cons,squares,List.map_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul] at h ih ⊢
    omega

end Erdos77BlockSquares
#print axioms Erdos77BlockSquares.sum_square_bound
